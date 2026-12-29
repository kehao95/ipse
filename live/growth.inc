// Included in search.cpp. Workers only construct candidates. The writer
// registers the checked result, waiting positions and wakeups atomically.
void enable_growth(Store& db) {
    db.enable_pass(growth,[&] {
        db.exec(R"sql(
CREATE TABLE methods(
 id INTEGER PRIMARY KEY, owner TEXT NOT NULL REFERENCES questions,
 pattern TEXT NOT NULL, source INTEGER REFERENCES items, UNIQUE(owner,pattern));
CREATE TABLE growth_waits(
 id INTEGER PRIMARY KEY, target INTEGER NOT NULL REFERENCES requests,
 rule INTEGER NOT NULL REFERENCES items, UNIQUE(target,rule));
CREATE TABLE growth_routes(
 id INTEGER PRIMARY KEY, target INTEGER NOT NULL REFERENCES requests,
 rule INTEGER NOT NULL REFERENCES items, job INTEGER NOT NULL UNIQUE REFERENCES jobs,
 UNIQUE(target,rule));
CREATE TABLE growth_inputs(
 route INTEGER NOT NULL REFERENCES growth_routes, position INTEGER NOT NULL,
 needed INTEGER NOT NULL REFERENCES requests, PRIMARY KEY(route,position));
CREATE INDEX by_gap ON growth_inputs(needed,route);
CREATE TABLE growth_representatives(
 target INTEGER NOT NULL REFERENCES requests, shape TEXT NOT NULL, support TEXT NOT NULL,
 route INTEGER NOT NULL REFERENCES growth_routes, PRIMARY KEY(target,shape,support));
CREATE INDEX by_representative ON growth_representatives(route);
)sql");
        const auto hi=first(db,"SELECT coalesce(max(id),0) FROM requests")[0];
        if (hi!="0") task(db,"grow-revisit","0 "+hi,true);
        auto items=first(db,"SELECT coalesce(max(id),0) FROM items")[0];
        if (items!="0") task(db,"grow-history","0 "+items);
        // Earlier failed transfers are also evidence. Never replay a
        // restricted instances-only link as authorization for a rule.
        for (auto& r:db.rows("SELECT src,dst FROM links WHERE policy!='instances' AND enabled=1"))
            task(db,"grow-link",r[0]+" "+r[1]+" 0 "+first(db,"SELECT coalesce(max(id),0) FROM items")[0]);
    });
}

void schedule_meets(Store& db,const string& route_id) {
    // The later registration sees both orientations. The shared request id
    // includes its owner and complete environment.
    for (const auto& r:db.rows(
            "SELECT a.id,b.id,i.position FROM growth_inputs i JOIN growth_routes a ON a.id=i.route "
            "JOIN growth_routes b ON b.target=i.needed "
            "JOIN growth_representatives u ON u.route=a.id JOIN growth_representatives v ON v.route=b.id "
            "WHERE (a.id=? OR b.id=?) AND a.id!=b.id ORDER BY a.id,b.id,i.position",
            {route_id,route_id}))
        task(db,"meet",r[0]+" "+r[1]+" "+r[2],true);
}

// Do not admit a dependent codomain with an escaping slot as a request.
bool independent(T t,const Names& binders) {
    if (!t) return true;
    if (t->tag==Tag::var && binders.contains(t->name)) return false;
    return independent(t->left,binders) && independent(t->right,binders);
}

void add_method(Store& db,const string& owner,const string& pattern,const string& source) {
    if (!db.rows("SELECT 1 FROM methods WHERE owner=? AND pattern=?",{owner,pattern}).empty()) return;
    db.exec("INSERT INTO methods(owner,pattern,source) VALUES(?,?,NULLIF(?,''))",{owner,pattern,source});
    const auto id=to_string(db.last_id());
    for (auto& r:db.rows("SELECT id FROM requests WHERE owner=? ORDER BY id",{owner}))
        task(db,"instantiate",id+" "+r[0],true);
}

Commit generate(Store& db,const Job& job,const Row& a) {
    if (job.kind=="grow-history" && a.size()==2) return [&db,a] {
        auto rows=db.rows("SELECT id FROM items WHERE id>? AND id<=? AND origin IN "
                          "('apply','compose','candidate-seek','meet','specialize','suggest') ORDER BY id LIMIT "+
                          to_string(page),a);
        for (auto& r:rows) task(db,"learn",r[0]);
        if (rows.size()==page) task(db,"grow-history",rows.back()[0]+" "+a[1]);
    };
    if (job.kind=="learn" && a.size()==1) {
        auto pattern=learn(item(db,a[0]));
        if (!pattern) return []{};
        return [&db,a,pattern=*pattern] {
            const auto owner=first(db,"SELECT owner FROM items WHERE id=?",a)[0];
            add_method(db,owner,pattern,a[0]);
            for (auto& r:db.rows("SELECT dst FROM links WHERE src=? AND enabled=1 "
                                 "AND policy!='instances' ORDER BY dst",{owner}))
                add_method(db,r[0],pattern,a[0]);
        };
    }
    if (job.kind=="instantiate" && a.size()==2) {
        auto r=first(db,"SELECT m.owner,m.pattern,r.question,q.deferred FROM methods m "
                        "JOIN requests r ON r.owner=m.owner JOIN questions q ON q.name=r.owner "
                        "WHERE m.id=? AND r.id=?",a);
        auto b=reuse_method(record::parse_question(r[2]),r[1],names(r[3]));
        if (!b) return []{};
        auto p=inspect(*b,question(db,r[0]));
        return [&db,job,owner=r[0],p=std::move(p)] { publish(db,owner,p,job,"",""); };
    }
    if (job.kind=="grow-revisit" && a.size()==2) return [&db,a] {
        const auto hi=first(db,"SELECT coalesce(max(seq),0) FROM active")[0];
        auto rows=db.rows("SELECT id FROM requests WHERE id>? AND id<=? ORDER BY id LIMIT "+
                          to_string(page),a);
        for (const auto& r:rows) task(db,"grow-scan",r[0]+" 0 "+hi,true);
        if (rows.size()==page) task(db,"grow-revisit",rows.back()[0]+" "+a[1]);
    };
    if (job.kind=="grow-link" && a.size()==4) return [&db,a] {
        auto rows=db.rows("SELECT id FROM items WHERE owner=? AND id>? AND id<=? AND "
                          "(origin IN ('apply','seek','candidate-seek','compose','meet','specialize','suggest') "
                          "OR EXISTS(SELECT 1 FROM revisions WHERE parent=? AND child=?)) "
                          "ORDER BY id LIMIT "+to_string(page),{a[0],a[2],a[3],a[0],a[1]});
        for (const auto& r:rows) task(db,"repair",r[0]+" "+a[1]);
        if (rows.size()==page) task(db,"grow-link",a[0]+" "+a[1]+" "+rows.back()[0]+" "+a[3]);
    };
    if (job.kind=="grow-scan" && a.size()==3) return [&db,a] {
        auto req=first(db,"SELECT owner,head FROM requests WHERE id=?",{a[0]});
        auto rows=db.rows("SELECT seq,item FROM active WHERE owner=? AND seq>? AND seq<=? "
                          "AND need<>'' AND (result=? OR result='*' OR ?='*') ORDER BY seq LIMIT "+
                          to_string(page),{req[0],a[1],a[2],req[1],req[1]});
        for (const auto& r:rows) task(db,"specialize",a[0]+" "+r[1],true);
        if (rows.size()==page) task(db,"grow-scan",a[0]+" "+rows.back()[0]+" "+a[2]);
    };
    if (job.kind=="repair" && a.size()==2) {
        const auto owner=a[1];
        first(db,"SELECT 1 FROM links JOIN items ON owner=src WHERE id=? AND dst=? AND "
                 "enabled=1 AND policy!='instances'",a);
        auto original=question(db,owner);
        auto proposal=conditional(item(db,a[0]),opened(original));
        if (!proposal) return []{};
        auto p=inspect(*proposal,original);
        return [&db,job,owner,a,p=std::move(p)] { publish(db,owner,p,job,a[0],""); };
    }
    if (job.kind=="grow-hints" && a.size()==3) return [&db,a] {
        const auto wait=first(db,"SELECT q.owner,w.rule FROM growth_waits w JOIN requests q "
                                 "ON w.target=q.id WHERE w.id=?",{a[0]});
        auto rows=db.rows("SELECT seq,item FROM active WHERE owner=? AND seq>? AND seq<=? "
                          "AND item!=? ORDER BY seq LIMIT "+to_string(page),{wait[0],a[1],a[2],wait[1]});
        for (auto& row:rows) task(db,"suggest",a[0]+" "+row[1]);
        if (rows.size()==page) task(db,"grow-hints",a[0]+" "+rows.back()[0]+" "+a[2]);
    };
    string req,left,right;
    std::optional<Route> plan;
    if (job.kind=="meet" && a.size()==3) {
        const auto r=first(db,"SELECT a.target,a.rule,b.rule FROM growth_inputs i "
            "JOIN growth_routes a ON a.id=i.route JOIN growth_routes b ON b.target=i.needed "
            "WHERE a.id=? AND b.id=? AND i.position=?",a);
        req=r[0]; left=r[1]; right=r[2];
    } else if (job.kind=="suggest" && a.size()==2) {
        auto wait=first(db,"SELECT w.target,w.rule FROM growth_waits w JOIN requests q ON q.id=w.target "
                            "JOIN items i ON i.owner=q.owner WHERE w.id=? AND i.id=?",a);
        req=wait[0]; left=wait[1]; right=a[1];
    } else if (job.kind=="specialize" && a.size()==2) {
        req=a[0]; left=a[1];
    } else throw std::runtime_error("bad growth task");
    const auto r=first(db,"SELECT r.owner,r.question FROM requests r JOIN items i ON i.owner=r.owner "
                          "WHERE r.id=? AND i.id=?",{req,left});
    const auto owner=r[0];
    auto goal=record::parse_question(r[1]);
    auto source=item(db,left);
    if (right.empty()) {
        bool waiting=false;
        plan=specialize(source,goal,&waiting);
        if (waiting) return [&db,req,left] {
            db.exec("INSERT INTO growth_waits(target,rule) VALUES(?,?)",{req,left});
            const auto wait=to_string(db.last_id());
            const auto hi=first(db,"SELECT coalesce(max(seq),0) FROM active")[0];
            task(db,"grow-hints",wait+" 0 "+hi);
        };
    } else if (job.kind=="suggest") {
        auto h=item(db,right);
        plan=specialize(source,goal,nullptr,&h);
    } else {
        first(db,"SELECT 1 FROM items WHERE id=? AND owner=?",{right,owner});
        plan=meet(source,item(db,right),std::stoul(a[2]),goal);
    }
    if (!plan) return []{};
    auto p=inspect(plan->function,question(db,owner));
    const auto shape=record::encode(plan->function.problem);
    const bool existing=right.empty() && record::encode(source.problem)==shape;
    const auto blocked=names(first(db,"SELECT deferred FROM questions WHERE name=?",{owner})[0]);
    // A specialization may introduce constants occurring only in the goal.
    // A join only reuses its two checked inputs, including imported material.
    if (job.kind!="meet" && !blocked.empty()) {
        auto original=names(support(source));
        for (const auto& name:names(p.support))
            if (blocked.contains(name) && !original.contains(name)) return []{};
    }
    std::vector<Row> inputs;
    for (auto& q:plan->inputs) {
        Row row{record::encode(q),key(q,q.goal)};
        Names bound;
        for (auto t=q.goal;t->tag==Tag::pi;) {
            bound.insert(t->name);
            t=t->right;
            if (t->tag!=Tag::pi && independent(t,bound)) {
                q.goal=t;
                row.insert(row.end(),{record::encode(q),key(q,t)});
            }
        }
        inputs.push_back(std::move(row));
    }
    return [&db,job,req,left,right,shape,owner,existing,p=std::move(p),inputs=std::move(inputs)] {
        string id=left;
        if (!existing) {
            publish(db,owner,p,job,left,right);
            id=first(db,"SELECT item FROM uses WHERE job=?",{to_string(job.id)})[0];
        }
        db.exec("INSERT INTO growth_routes(target,rule,job) VALUES(?,?,?) "
                "ON CONFLICT(target,rule) DO NOTHING",{req,id,to_string(job.id)});
        const auto row=first(db,"SELECT id,job FROM growth_routes WHERE target=? AND rule=?",{req,id});
        if (row[1]!=to_string(job.id)) return;
        const auto route_id=row[0];
        for (size_t i=0;i<inputs.size();++i) {
            const auto& u=inputs[i];
            auto child=add_request(db,owner,u[0],u[1]);
            db.exec("INSERT INTO growth_inputs VALUES(?,?,?)",{route_id,to_string(i),child});
            if (u.size()==4) add_request(db,owner,u[2],u[3]);
        }
        // Keep distinct derivations. Only the first for each shape AND
        // support participates in speculative joins. Not a logical quotient.
        db.exec("INSERT INTO growth_representatives VALUES(?,?,?,?) ON CONFLICT DO NOTHING",
                {req,shape,p.support,route_id});
        schedule_meets(db,route_id);
    };
}
