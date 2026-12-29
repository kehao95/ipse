// One writer serializes the changes of state. Workers operate on immutable
// inputs, including the identity of each argument occurrence. No worklist,
// search result or support summary has authority to certify an answer.
#include "search.hpp"
#include "growth.hpp"
#include "theory.hpp"
#include "terms.hpp"
#include "explore/proof_search.hpp"

#include <algorithm>
#include <chrono>
#include <condition_variable>
#include <exception>
#include <iostream>
#include <map>
#include <fstream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <thread>

namespace ipse::live {
using std::string;
using std::to_string;
using Row = std::vector<string>;
using Names = std::set<string>;

void init(Store& db) {
    db.transaction([&] {
        const auto existing=db.rows(
            "SELECT name FROM sqlite_master WHERE type='table' AND name IN ("
            "'blocked','questions','revisions','sources','links','items','uses',"
            "'active','folded','distinctions','answers')");
        if (!existing.empty() && existing.size()!=11)
            throw std::runtime_error("incomplete live search schema");
        db.exec(R"sql(
CREATE TABLE IF NOT EXISTS blocked(
 job INTEGER PRIMARY KEY REFERENCES jobs, reason TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS questions(
 name TEXT PRIMARY KEY, question TEXT NOT NULL, deferred TEXT NOT NULL,
 horn INTEGER NOT NULL, compact INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS revisions(
 child TEXT PRIMARY KEY REFERENCES questions, parent TEXT REFERENCES questions, removed TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS sources(
 id INTEGER PRIMARY KEY, owner TEXT NOT NULL REFERENCES questions, bundle TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS links(
 src TEXT REFERENCES questions, dst TEXT REFERENCES questions,
 policy TEXT NOT NULL CHECK(policy IN ('instances','after-root','live')),
 enabled INTEGER NOT NULL CHECK(enabled IN (0,1)), PRIMARY KEY(src,dst));
CREATE TABLE IF NOT EXISTS items(
 id INTEGER PRIMARY KEY, owner TEXT NOT NULL REFERENCES questions,
 bundle TEXT NOT NULL, head TEXT NOT NULL, need TEXT NOT NULL, support TEXT NOT NULL,
 origin TEXT NOT NULL, left_id INTEGER, right_id INTEGER, job INTEGER,
 cost INTEGER NOT NULL, UNIQUE(owner,bundle));
CREATE TABLE IF NOT EXISTS uses(
 item INTEGER REFERENCES items, job INTEGER PRIMARY KEY REFERENCES jobs,
 operation TEXT NOT NULL, first_arg INTEGER, second_arg INTEGER);
CREATE TABLE IF NOT EXISTS active(
 seq INTEGER PRIMARY KEY, item INTEGER UNIQUE NOT NULL REFERENCES items,
 owner TEXT NOT NULL REFERENCES questions, head TEXT NOT NULL, need TEXT NOT NULL,
 result TEXT NOT NULL DEFAULT '*');
CREATE TABLE IF NOT EXISTS folded(
 item INTEGER PRIMARY KEY REFERENCES items, representative INTEGER NOT NULL REFERENCES items,
 state TEXT NOT NULL, cause INTEGER);
CREATE TABLE IF NOT EXISTS distinctions(
 id INTEGER PRIMARY KEY, owner TEXT NOT NULL REFERENCES questions, old_item INTEGER NOT NULL,
 new_item INTEGER NOT NULL, keep TEXT NOT NULL, lost TEXT NOT NULL,
 job INTEGER UNIQUE NOT NULL REFERENCES jobs);
CREATE TABLE IF NOT EXISTS answers(
 item INTEGER PRIMARY KEY REFERENCES items, owner TEXT REFERENCES questions, bundle TEXT NOT NULL,
 support TEXT NOT NULL);
CREATE INDEX IF NOT EXISTS by_type ON active(owner,head,seq);
CREATE INDEX IF NOT EXISTS by_wait ON active(owner,need,seq);
CREATE INDEX IF NOT EXISTS by_answer ON answers(owner,item);
CREATE INDEX IF NOT EXISTS by_use ON uses(item,operation);
CREATE INDEX IF NOT EXISTS by_source ON items(owner,id);
)sql");
    });
}

namespace {
Row first(Store& db,const string& sql,const Row& args={}) {
    auto v=db.rows(sql,args);
    if (v.size()!=1) throw std::runtime_error("missing or ambiguous workspace record");
    return v.front();
}

Row tokens(const string& s) {
    std::istringstream in(s);
    Row v;
    string w;
    while (in >> w) v.push_back(w);
    return v;
}
Names names(string s) {
    std::replace(s.begin(),s.end(),',',' ');
    auto v=tokens(s);
    return {v.begin(),v.end()};
}
string join(const Names& ns) {
    string s;
    for (const auto& n:ns) s+=(s.empty()?"":" ")+n;
    return s;
}
bool covers(const Names& superset,const Names& wanted) {
    return std::includes(superset.begin(),superset.end(),wanted.begin(),wanted.end());
}

Problem question(Store& db,const string& name) {
    return record::parse_question(first(db,"SELECT question FROM questions WHERE name=?",{name})[0]);
}
// Most applications share every declaration of their owning question.
// Elide only an identical canonical prefix. A smaller exported signature
// stays self-contained. The portable format outside SQLite never changes.
string prefix(const string& encoded) {
    auto end=encoded.find("\ngoal ");
    if (!encoded.starts_with("ipse1 question\n") || end==string::npos)
        throw std::runtime_error("invalid question prefix");
    const auto begin=encoded.find('\n');
    return "ipse1 bundle"+encoded.substr(begin,end+1-begin);
}
string pack(const Bundle& b,const string& base) {
    auto full=record::encode(b);
    return full.starts_with(base) ? "=" + full.substr(base.size()) : full;
}
Bundle unpack(const string& bytes,const string& q) {
    return record::parse_bundle(bytes.starts_with("=") ? prefix(q)+bytes.substr(1) : bytes);
}
Bundle item(Store& db,const string& id) {
    const auto r=first(db,"SELECT bundle,question FROM items i JOIN questions q ON q.name=i.owner "
                          "WHERE i.id=?",{id});
    return unpack(r[0],r[1]);
}

// Only use propositional folding when no consumer can inspect a proof term.
bool horn(const Problem& q) {
    for (const auto& d:q.signature)
        if (d.body || (d.type->tag!=Tag::type && !proof_search::Search::horn(d.type))) return false;
    for (const auto& b:q.context) if (!proof_search::Search::horn(b.type)) return false;
    return proof_search::Search::horn(q.goal);
}

void task(Store& db,const string& op,const string& args,bool urgent=false) {
    db.enqueue(op+" "+args,op,args,urgent);
}

constexpr auto composition = "compose.v1";
constexpr auto online = "distill.v1";
constexpr auto directed = "directed.v1";
constexpr auto binding = "binding.v1";
constexpr auto opposition = "oppose.v1";
constexpr auto growth = "grow.v1";
constexpr auto candidates = "candidates.v1";

void apply_task(Store& db,const string& rule,const string& input,bool focused) {
    const auto args=rule+" "+input;
    task(db,"apply",args,focused);
    // A request can arrive after this pair entered the ordinary queue.
    if (focused) {
        db.exec("UPDATE jobs SET urgent=1 WHERE unique_key=? AND state='ready' AND urgent=0",
                {"apply "+args});
        // Only claim a dispatch while it can still change a worker's choice.
        // An older, already completed application remains available by use.
        db.exec("INSERT INTO request_dispatch(job,target,rule,input) "
                "SELECT j.id,r.target,r.rule,? FROM request_routes r JOIN jobs j ON j.unique_key=? "
                "WHERE r.rule=? AND j.state='ready' ON CONFLICT(job,target) DO NOTHING",
                {input,"apply "+args,rule});
    }
}

bool requested(Store& db,const string& rule) {
    return !db.rows("SELECT 1 FROM request_routes WHERE rule=? LIMIT 1",{rule}).empty();
}

void new_root(Store& db,const string& owner) {
    if (db.pass_enabled(directed)) task(db,"request-root",owner,true);
}

// Activation has its own sequence: an old sleeping item may be the last
// party to arrive. At that moment it must see *all* prior active items.
void activate(Store& db,const string& id,const string& result="*") {
    db.exec("INSERT INTO active(item,owner,head,need,result) "
            "SELECT id,owner,head,need,? FROM items WHERE id=?", {result,id});
    const auto seq=to_string(db.last_id());
    task(db,"scan",seq+" 0",true);
    if (db.pass_enabled(growth))
        for (auto& r:db.rows("SELECT w.id FROM growth_waits w JOIN requests q ON w.target=q.id "
                             "JOIN items i ON i.owner=q.owner WHERE i.id=? AND w.rule!=i.id ORDER BY w.id",{id}))
            task(db,"suggest",r[0]+" "+id);
    auto role=first(db,"SELECT need,origin FROM items WHERE id=?",{id});
    if (!role[0].empty() && db.pass_enabled(composition))
        task(db,"rules",seq+" 0");
    if (!role[0].empty() && db.pass_enabled(directed)) {
        const auto hi=first(db,"SELECT coalesce(max(id),0) FROM requests")[0];
        if (hi!="0") task(db,"request-wake",seq+" 0 "+hi,true);
    }
    if (role[0]=="$pi") task(db,"seek",id+" 1 "+seq);
    // Catch function obligations already attempted before an import. Pin
    // the horizon, so resuming never observes a different set of inputs.
    if ((role[1]=="import" || role[1]=="law" || role[1]=="compose" || role[1]=="repair" || role[1]=="meet" || role[1]=="specialize" || role[1]=="suggest") && !db.rows(
            "SELECT 1 FROM active WHERE owner=(SELECT owner FROM items WHERE id=?) "
            "AND need='$pi' AND seq<? LIMIT 1",{id,seq}).empty())
        task(db,"wake",seq+" 0",true);
}

// A page pins its upper endpoint to the later activation. Splitting a page
// and publishing all its matches happen in the same transaction.
constexpr int page = 32;

string result_key(const Bundle& rule) {
    try {
        if (auto result=codomain(rule)) return key(rule.problem,*result);
    } catch (const Interrupted&) {
        // A shape hint is optional, even if unfolding takes too much work.
    }
    return "*";
}

// The live workspace schema is additive. Derive the new index once for
// existing workspaces, without changing pending jobs or activation order.
void prepare_rule_index(Store& db) {
    if (db.rows("SELECT 1 FROM sqlite_master WHERE type='table' AND name='active'").empty() ||
        !db.rows("SELECT 1 FROM sqlite_master WHERE type='index' AND name='by_rule_result'").empty())
        return;
    db.transaction([&] {
        if (db.rows("SELECT 1 FROM pragma_table_info('active') WHERE name='result'").empty()) {
            db.exec("ALTER TABLE active ADD COLUMN result TEXT NOT NULL DEFAULT '*'");
            string cursor="0";
            for (;;) {
                const auto rows=db.rows("SELECT seq,item FROM active WHERE seq>? AND need<>'' "
                                        "ORDER BY seq LIMIT "+to_string(page),{cursor});
                if (rows.empty()) break;
                for (const auto& r:rows)
                    db.exec("UPDATE active SET result=? WHERE seq=?",{result_key(item(db,r[1])),r[0]});
                cursor=rows.back()[0];
            }
        }
        db.exec("CREATE INDEX by_rule_result ON active(owner,result,seq) WHERE need<>'';"
                "CREATE INDEX by_rule_seq ON active(owner,seq) WHERE need<>''");
    });
}

void scan(Store& db,const string& seq,const string& cursor) {
    const auto a=first(db,"SELECT item,owner,head,need FROM active WHERE seq=?",{seq});
    const auto rows=db.rows(
        "SELECT seq,item,head,need FROM active WHERE owner=? AND seq>? AND seq<? AND "
        "((need<>'' AND (need=? OR need='*' OR ?='*')) OR "
        "(?<>'' AND (head=? OR head='*' OR ?='*'))) ORDER BY seq LIMIT "+to_string(page),
        {a[1],cursor,seq,a[2],a[2],a[3],a[3],a[3]});
    const bool goals=db.pass_enabled(directed);
    auto pair=[&](const string& f,const string& need,const string& x,const string& head) {
        if (need.empty() || (need!=head && head!="*" && need!="*")) return;
        if (goals) apply_task(db,f,x,requested(db,f));
        else task(db,"apply",f+" "+x,true);
    };
    for (const auto& r:rows) {
        pair(a[0],a[3],r[1],r[2]);
        pair(r[1],r[3],a[0],a[2]);
    }
    if (rows.size()==page) task(db,"scan",seq+" "+rows.back()[0]);
}

// Each ordered pair belongs to the later activation. Index each direction
// separately so an unrelated key never consumes the page's scan window.
void rules(Store& db,const string& seq,const string& cursor,const string& direction) {
    const auto a=first(db,"SELECT item,owner,need,result FROM active WHERE seq=?",{seq});
    if (a[2].empty()) return;
    const auto meet=[&](bool with_outer) {
        const auto& shape=a[with_outer?3:2];
        const string column=with_outer?"need":"result";
        const string index=shape=="*"?"by_rule_seq":with_outer?"by_wait":"by_rule_result";
        const string base="SELECT seq,item FROM active INDEXED BY "+index+
                          " WHERE owner=?1 AND seq>?2 AND seq"+(with_outer?"<":"<=")+
                          "?3 AND need<>''";
        Row args{a[1],cursor,seq};
        string sql=base;
        if (shape!="*") {
            // Separate keyed ranges allow SQLite to merge in seq order
            // directly from the index, including the wildcard range.
            sql=base+" AND "+column+"=?4 UNION ALL "+base+" AND "+column+"='*'";
            args.push_back(shape);
        }
        const auto rows=db.rows(sql+" ORDER BY seq LIMIT "+to_string(page),args);
        for (const auto& r:rows) {
            const auto& outer=with_outer?r[1]:a[0];
            const auto& inner=with_outer?a[0]:r[1];
            task(db,"compose",outer+" "+inner);
        }
        if (rows.size()==page)
            task(db,"rules",seq+" "+rows.back()[0]+(with_outer?" outer":" inner"));
    };
    if (direction.empty() || direction=="inner") meet(false);
    if (direction.empty() || direction=="outer") meet(true);
}

void enable_directed(Store& db) {
    db.enable_pass(directed,[&]{
        db.exec(R"sql(
CREATE TABLE requests(
 id INTEGER PRIMARY KEY, owner TEXT NOT NULL REFERENCES questions,
 question TEXT NOT NULL, head TEXT NOT NULL, UNIQUE(owner,question));
CREATE INDEX requests_by_head ON requests(owner,head,id);
CREATE TABLE request_routes(
 target INTEGER NOT NULL REFERENCES requests, premise INTEGER NOT NULL REFERENCES requests,
 rule INTEGER NOT NULL REFERENCES items, job INTEGER UNIQUE NOT NULL REFERENCES jobs,
 PRIMARY KEY(target,rule));
CREATE INDEX routes_by_rule ON request_routes(rule);
)sql");
        auto hi=first(db,"SELECT coalesce(max(rowid),0) FROM questions")[0];
        if (hi!="0") task(db,"request-roots","0 "+hi,true);
    });
}

void enable_binding(Store& db) {
    db.enable_pass(binding,[&]{
        db.exec(R"sql(
CREATE TABLE request_dispatch(
 job INTEGER NOT NULL REFERENCES jobs, target INTEGER NOT NULL, rule INTEGER NOT NULL,
 input INTEGER NOT NULL REFERENCES items,
 FOREIGN KEY(target,rule) REFERENCES request_routes(target,rule), PRIMARY KEY(job,target));
)sql");
        const auto hi=first(db,"SELECT coalesce(max(id),0) FROM requests")[0];
        if (hi!="0") task(db,"request-revisit","0 "+hi,true);
    });
}

string add_request(Store& db,const string& owner,const string& goal,const string& head) {
    if (const auto rows=db.rows("SELECT id FROM requests WHERE owner=? AND question=?",{owner,goal});
        !rows.empty()) return rows[0][0];
    db.exec("INSERT INTO requests(owner,question,head) VALUES(?,?,?)",{owner,goal,head});
    const auto id=to_string(db.last_id());
    if (db.pass_enabled(opposition) && !db.rows("SELECT 1 FROM opposition WHERE owner=?",{owner}).empty())
        task(db,"oppose",id,true);
    if (db.pass_enabled(growth))
        for (auto& r:db.rows("SELECT id FROM methods WHERE owner=? ORDER BY id",{owner}))
            task(db,"instantiate",r[0]+" "+id,true);
    const auto hi=first(db,"SELECT coalesce(max(seq),0) FROM active")[0];
    if (hi!="0") task(db,"request-scan",id+" 0 "+hi+" bound",true);
    return id;
}

// Each new request sees earlier rules, and every later rule sees earlier
// requests. The same pair has one job even if the searches overlap.
void request_scan(Store& db,const Row& a) {
    const auto req=first(db,"SELECT owner,head FROM requests WHERE id=?",{a[0]});
    const auto rows=db.rows("SELECT seq,item FROM active WHERE owner=? AND seq>? AND seq<=? "
                            "AND need<>'' AND (result=? OR result='*' OR ?='*') "
                            "ORDER BY seq LIMIT "+to_string(page),{req[0],a[1],a[2],req[1],req[1]});
    const bool grow=db.pass_enabled(growth);
    for (const auto& row:rows) {
        task(db,"request-route",a[0]+" "+row[1]+" bound",true);
        if (grow) task(db,"specialize",a[0]+" "+row[1],true);
    }
    if (rows.size()==page && rows.back()[0]!=a[2])
        task(db,"request-scan",a[0]+" "+rows.back()[0]+" "+a[2]+" bound",true);
}

void request_wake(Store& db,const Row& a) {
    const auto rule=first(db,"SELECT item,owner,result FROM active WHERE seq=?",{a[0]});
    const auto rows=db.rows("SELECT id FROM requests WHERE owner=? AND id>? AND id<=? "
                            "AND (head=? OR head='*' OR ?='*') "
                            "ORDER BY id LIMIT "+to_string(page),{rule[1],a[1],a[2],rule[2],rule[2]});
    const bool grow=db.pass_enabled(growth);
    for (const auto& row:rows) {
        task(db,"request-route",row[0]+" "+rule[0]+" bound",true);
        if (grow) task(db,"specialize",row[0]+" "+rule[0],true);
    }
    if (rows.size()==page && rows.back()[0]!=a[2])
        task(db,"request-wake",a[0]+" "+rows.back()[0]+" "+a[2],true);
}

// Promote work for supplies that arrived before the route was checked.
// Later supplies meet the same rule through the regular activation scan.
void request_feed(Store& db,const Row& a) {
    const auto rule=first(db,"SELECT owner,need FROM active WHERE item=?",{a[0]});
    const auto rows=db.rows("SELECT seq,item FROM active WHERE owner=? AND seq>? AND seq<=? "
                            "AND item!=? AND (head=? OR head='*' OR ?='*') "
                            "ORDER BY seq LIMIT "+to_string(page),{rule[0],a[1],a[2],a[0],rule[1],rule[1]});
    for (const auto& row:rows) apply_task(db,a[0],row[1],true);
    if (rows.size()==page && rows.back()[0]!=a[2])
        task(db,"request-feed",a[0]+" "+rows.back()[0]+" "+a[2],true);
}

Problem contrary(Problem q,const string& empty) {
    q.goal=arrow(q.goal,c(empty));
    return q;
}

void enable_candidates(Store& db) {
    db.enable_pass(candidates,[&]{
        db.exec(R"sql(
CREATE TABLE candidate_queries(
 id INTEGER PRIMARY KEY, owner TEXT NOT NULL REFERENCES questions,
 label TEXT NOT NULL, question TEXT NOT NULL, empty_symbol TEXT NOT NULL,
 search_exclusion INTEGER NOT NULL CHECK(search_exclusion IN (0,1)),
 UNIQUE(owner,label), UNIQUE(owner,question,empty_symbol));
CREATE INDEX candidates_by_owner ON candidate_queries(owner,id);
CREATE TABLE candidate_results(
 candidate INTEGER NOT NULL REFERENCES candidate_queries,
 sense TEXT NOT NULL CHECK(sense IN ('witness','exclusion')),
 item INTEGER NOT NULL REFERENCES items, job INTEGER NOT NULL REFERENCES jobs,
 bundle TEXT NOT NULL, PRIMARY KEY(candidate,sense,item));
CREATE TABLE candidate_paused(
 job INTEGER PRIMARY KEY REFERENCES jobs, candidate INTEGER NOT NULL REFERENCES candidate_queries,
 exclusion INTEGER NOT NULL REFERENCES items);
)sql");
    });
}

void register_candidate(Store& db,const string& owner,const string& label,
                        const Problem& q,const string& empty,bool search_exclusion) {
    const auto encoded=record::encode(q);
    const auto old=db.rows("SELECT id,question,empty_symbol,search_exclusion FROM candidate_queries "
                           "WHERE owner=? AND label=?",{owner,label});
    if (!old.empty()) {
        if (old[0][1]!=encoded || old[0][2]!=empty)
            throw std::runtime_error("candidate label already names a different question");
        if (search_exclusion && old[0][3]=="0") {
            db.exec("UPDATE candidate_queries SET search_exclusion=1 WHERE id=?",{old[0][0]});
            task(db,"candidate-seek",old[0][0]+" exclusion 1",true);
        }
        return;
    }
    db.exec("INSERT INTO candidate_queries(owner,label,question,empty_symbol,search_exclusion) VALUES(?,?,?,?,?)",
            {owner,label,encoded,empty,search_exclusion?"1":"0"});
    const auto id=to_string(db.last_id());
    const auto hi=first(db,"SELECT coalesce(max(id),0) FROM items WHERE owner=?",{owner})[0];
    if (hi!="0") task(db,"candidate-scan",id+" 0 "+hi,true);
    if (search_exclusion) task(db,"candidate-seek",id+" exclusion 1",true);
    task(db,"candidate-seek",id+" witness 1");
}

void notify_candidates(Store& db,const string& owner,const string& item_id) {
    if (!db.pass_enabled(candidates)) return;
    const auto hi=first(db,"SELECT coalesce(max(id),0) FROM candidate_queries WHERE owner=?",{owner})[0];
    if (hi!="0") task(db,"candidate-wake",item_id+" 0 "+hi,true);
}

struct Proposal {
    string bundle,head,need,result="*",support,answer,answer_support;
    long long cost=0;
    bool atom=false,nested=false;
};

long long size(T t) {
    return t ? 1+size(t->left)+size(t->right) : 0;
}

Proposal inspect(const Bundle& b,const Problem& q) {
    Proposal p;
    const auto base=prefix(record::encode(q));
    p.bundle=pack(b,base);
    p.head=key(b.problem,b.problem.goal);
    if (auto ty=domain(b)) {
        p.head="$pi";
        p.need=key(b.problem,*ty);
        p.result=result_key(b);
        p.nested=function_type(b,*ty);
        if (p.nested) p.need="$pi";
    }
    p.support=support(b);
    p.cost=size(b.proof.term);
    p.atom=b.problem.goal->tag==Tag::con && p.head!="*";
    if (auto answer=finish(b,q)) {
        p.answer=pack(*answer,base);
        p.answer_support=support(*answer);
    }
    return p;
}

void request_test(Store& db,const string& id,const string& rep) {
    task(db,"distinguish",id+" "+rep,true);
}

// Ground atoms with the same current reading may have incompatible
// futures. Defer only their use in the local table, never their evidence.
void organize(Store& db,const string& owner,const string& id,const Proposal& p) {
    if (p.atom) {
        const auto policy=first(db,"SELECT horn,compact FROM questions WHERE name=?",{owner});
        if (policy[0]=="1") {
            auto rows=db.rows("SELECT item,support,cost FROM active JOIN items ON active.item=items.id "
                              "WHERE active.owner=? AND active.head=? ORDER BY seq",{owner,p.head});
            for (const auto& r:rows) {
                if (covers(names(p.support),names(r[1])) && std::stoll(r[2])<=p.cost) {
                    db.exec("INSERT INTO folded VALUES(?,?,'covered',NULL)",{id,r[0]});
                    return;
                }
            }
            if (!rows.empty()) {
                const auto& rep=rows.front()[0];
                db.exec("INSERT INTO folded VALUES(?,?,'pending',NULL)",{id,rep});
                if (policy[1]=="0") request_test(db,id,rep);
                return;
            }
        }
    }
    activate(db,id,p.result);
}

// Each receiving question can compare its own derivations and those
// explicitly shared with it. Source-specific inputs need not transfer:
// only the resulting closed rule can be used in the receiving context.
void receive(Store& db,const string& target,const string& id) {
    db.exec("INSERT INTO inbox(target,item) VALUES(?,?) ON CONFLICT(target,item) DO NOTHING",
            {target,id});
    const auto seq=first(db,"SELECT seq FROM inbox WHERE target=? AND item=?",{target,id})[0];
    task(db,"compare",seq+" 0");
}

void route(Store& db,const string& owner,const string& id) {
    receive(db,owner,id);
    for (const auto& r:db.rows("SELECT dst FROM links WHERE src=? AND enabled=1 "
                               "AND policy!='instances' ORDER BY dst",{owner}))
        receive(db,r[0],id);
}

void compare_page(Store& db,const string& seq,const string& cursor) {
    const auto to=first(db,"SELECT target,item FROM inbox WHERE seq=?",{seq});
    auto pairs=db.rows("SELECT seq,item FROM inbox WHERE target=? AND seq>? AND seq<? "
                       "ORDER BY seq LIMIT "+to_string(page),{to[0],cursor,seq});
    for (const auto& r:pairs)
        task(db,"distill",to[0]+" "+r[1]+" "+to[1]);
    if (pairs.size()==page) task(db,"compare",seq+" "+pairs.back()[0]);
}

// Register only the cut at activation. Visiting old material consumes
// normal job budget. A page commits its children and successor together.
// Activations and publications beyond the cut already run the live hooks.
void backlog(Store& db,const string& pass,const string& cursor,const string& high) {
    if (!db.pass_enabled(pass)) throw std::runtime_error("inactive backfill");
    Row last;
    if (pass==composition) {
        const auto rows=db.rows("SELECT seq FROM active WHERE seq>? AND seq<=? "
                                "AND need<>'' ORDER BY seq LIMIT "+to_string(page),{cursor,high});
        for (const auto& r:rows) task(db,"rules",r[0]+" 0");
        if (rows.size()==page) last=rows.back();
    } else if (pass==online) {
        const auto rows=db.rows("SELECT id,owner FROM items WHERE id>? AND id<=? AND EXISTS "
            "(SELECT 1 FROM uses WHERE item=items.id AND operation IN ('apply','compose','seek','candidate-seek','meet','specialize','suggest')) "
            "ORDER BY id LIMIT "+to_string(page),{cursor,high});
        for (const auto& r:rows) route(db,r[1],r[0]);
        if (rows.size()==page) last=rows.back();
    } else throw std::runtime_error("unknown backfill");
    if (!last.empty() && last[0]!=high)
        task(db,"backfill",pass+" "+last[0]+" "+high);
}

void enable_online(Store& db) {
    db.enable_pass(online,[&]{
        prepare_theory(db);
        db.exec(R"sql(
CREATE TABLE inbox(
 seq INTEGER PRIMARY KEY, target TEXT NOT NULL REFERENCES questions,
 item INTEGER NOT NULL REFERENCES items, UNIQUE(target,item));
CREATE TABLE discoveries(
 job INTEGER NOT NULL REFERENCES jobs, law INTEGER NOT NULL REFERENCES laws,
 PRIMARY KEY(job,law));
)sql");
        auto hi=first(db,"SELECT coalesce(max(id),0) FROM items")[0];
        if (hi!="0") task(db,"backfill",string(online)+" 0 "+hi);
    });
}

void share(Store& db,const string& owner,const string& dst,const string& policy,
           const string& id,const string& op) {
    if (policy=="instances" && (op=="extract" || op=="compose" || op=="meet" || op=="specialize" || op=="suggest")) return;
    if (op!="extract" && policy!="instances" && db.pass_enabled(online))
        receive(db,dst,id);
    task(db,"import",id+" "+dst,true);
    if (db.pass_enabled(growth) && policy!="instances" && op!="extract")
        task(db,"repair",id+" "+dst);
    if (op=="apply" && policy!="instances") task(db,"extract",id+" "+owner);
}

// Catch up on a newly granted link even if both sides have fallen idle.
// The immutable upper bound excludes items handled by subsequent publish.
void add_method(Store&,const string&,const string&,const string&);
void catchup(Store& db,const string& owner,const string& dst) {
    if (db.pass_enabled(growth) && !db.rows("SELECT 1 FROM links WHERE src=? AND dst=? "
            "AND enabled=1 AND policy!='instances'",{owner,dst}).empty()) {
        for (auto& r:db.rows("SELECT pattern,source FROM methods m JOIN items i ON m.source=i.id "
                             "WHERE m.owner=? AND i.owner=m.owner ORDER BY m.id",{owner}))
            add_method(db,dst,r[0],r[1]);
    }
    auto hi=first(db,"SELECT coalesce(max(id),0) FROM items WHERE owner=?",{owner})[0];
    if (hi!="0") task(db,"catchup",owner+" "+dst+" 0 "+hi,true);
}

void publish(Store& db,const string& owner,const Proposal& p,const Job& job,
             const string& left,const string& right) {
    auto jid=to_string(job.id);
    auto previous=db.rows("SELECT id FROM items WHERE owner=? AND bundle=?",{owner,p.bundle});
    string id;
    if (previous.empty()) {
        db.exec("INSERT INTO items(owner,bundle,head,need,support,origin,left_id,right_id,job,cost) "
                "VALUES(?,?,?,?,?,?,NULLIF(?,''),NULLIF(?,''),?,?)",
                {owner,p.bundle,p.head,p.need,p.support,job.kind,left,right,jid,to_string(p.cost)});
        id=to_string(db.last_id());
        if (!p.answer.empty())
            db.exec("INSERT INTO answers VALUES(?,?,?,?)",{id,owner,p.answer,p.answer_support});
        if (!p.answer.empty()) {
            const auto delayed=db.rows("SELECT dst FROM links WHERE src=? AND enabled=0",{owner});
            db.exec("UPDATE links SET enabled=1 WHERE src=? AND enabled=0",{owner});
            for (const auto& r:delayed) catchup(db,owner,r[0]);
        }
        // A revision inherits all later material, including a parent's
        // imports. The revision tree is acyclic; general links are not.
        for (const auto& r:db.rows("SELECT child FROM revisions WHERE parent=?",{owner}))
        {
            task(db,"import",id+" "+r[0],true);
            if (db.pass_enabled(growth)) task(db,"repair",id+" "+r[0]);
        }
    } else id=previous.front()[0];
    // Deduplicate the term, not its uses. An import can later be built
    // locally; an exported abstraction can later become a local argument.
    if (job.kind!="extract" && (previous.empty() ||
        db.rows("SELECT 1 FROM uses WHERE item=? AND operation!='extract' LIMIT 1",{id}).empty())) {
        // An extraction kept for export only can later become a real local
        // input. Use its activation cause for wake/seek; uses retains both.
        if (!previous.empty())
            db.exec("UPDATE items SET origin=?,left_id=NULLIF(?,''),right_id=NULLIF(?,''),job=? "
                    "WHERE id=?", {job.kind,left,right,jid,id});
        organize(db,owner,id,p);
    }
    if (previous.empty()) notify_candidates(db,owner,id);
    if (previous.empty() && db.pass_enabled(growth) &&
        (job.kind=="apply" || job.kind=="meet" || job.kind=="compose" ||
         job.kind=="specialize" || job.kind=="suggest" || job.kind=="candidate-seek"))
        task(db,"learn",id);
    if (job.kind=="apply" || job.kind=="extract" || job.kind=="seek" || job.kind=="compose" ||
        job.kind=="candidate-seek" || job.kind=="meet" || job.kind=="specialize" || job.kind=="suggest") {
        if (job.kind!="extract" && db.pass_enabled(online)) receive(db,owner,id);
        for (const auto& r:db.rows("SELECT dst,policy FROM links WHERE src=? AND enabled=1", {owner}))
            share(db,owner,r[0],r[1],id,job.kind);
    }
    db.exec("INSERT INTO uses VALUES(?,?,?,NULLIF(?,''),NULLIF(?,''))",
            {id,jid,job.kind,left,right});
}

// Distinguish two recorded routes by retaining exactly one support.
// This challenges the summary of these routes, never a theorem's truth.
struct Difference {
    string keep,lost;
};
Difference distinguish(const Bundle& old,const Bundle& fresh) {
    const auto a=names(support(old)), b=names(support(fresh));
    // Only a well-formed restriction of this signature is an observation.
    // Keep the symbols and the same local slots. Never silently drop a type.
    auto restricted=fresh.problem;
    Names keep,lost;
    std::erase_if(restricted.signature,[&](const Decl& d) {
        if (!d.assumption) return false;
        if (b.contains(d.name)) { keep.insert(d.name); return false; }
        if (a.contains(d.name)) lost.insert(d.name);
        return true;
    });
    if (!lost.empty()) {
        auto retained=check(restricted,fresh.proof);
        auto previous=check(restricted,old.proof);
        if (retained.status==Status::abort || previous.status==Status::abort)
            throw Interrupted("counterexample check budget");
        if (retained.status==Status::accept && previous.status==Status::reject)
            return {join(keep),join(lost)};
        throw std::runtime_error("withdrawal test disagrees with checked ground support");
    }
    return {};
}
void split(Store& db,const string& id,const string& rep,const Difference& d,const Job& job) {
    const auto r=db.rows("SELECT i.owner,i.head,i.support,i.cost FROM folded f JOIN items i ON f.item=i.id "
                         "WHERE f.item=? AND f.representative=? AND f.state='pending'",{id,rep});
    if (r.empty()) return;
    const auto& x=r[0];
    // Another worker may already have restored an equal or cheaper support.
    for (const auto& a:db.rows("SELECT support,cost FROM active a JOIN items i ON a.item=i.id "
                               "WHERE a.owner=? AND a.head=?", {x[0],x[1]})) {
        if (covers(names(x[2]),names(a[0])) && std::stoll(a[1])<=std::stoll(x[3])) {
            db.exec("UPDATE folded SET state='covered' WHERE item=?",{id});
            return;
        }
    }
    string cause;
    if (!d.lost.empty()) {
        db.exec("INSERT INTO distinctions(owner,old_item,new_item,keep,lost,job) VALUES(?,?,?,?,?,?)",
                {x[0],rep,id,d.keep,d.lost,to_string(job.id)});
        cause=to_string(db.last_id());
    }
    // Recovery without a witness (e.g. cheaper terms or local slots)
    // is conservative. It never counts as a confirmed distinction.
    db.exec("UPDATE folded SET state=?,cause=NULLIF(?,'') WHERE item=?",
            {cause.empty()?"retained":"restored",cause,id});
    activate(db,id);
}


using Commit = std::function<void()>;
// All expensive operations run on independently reconstructed inputs,
// outside the write transaction. No pointer survives in a durable job.
#include "growth.inc"

Commit compute(Store& db,const Job& job) {
    const auto a=tokens(job.payload);
    const auto& op=job.kind;
    if (op=="specialize" || op=="suggest" || op=="meet" || op=="repair" || op=="learn" || op=="instantiate" || op.starts_with("grow-")) {
        if (!db.pass_enabled(growth)) throw std::runtime_error("inactive growth pass");
        return generate(db,job,a);
    }
    if (op=="oppose" && a.size()==1) {
        auto r=first(db,"SELECT r.owner,r.question,o.empty_symbol FROM requests r JOIN opposition o "
                        "ON r.owner=o.owner WHERE r.id=?",a);
        auto q=record::parse_question(r[1]);
        if (q.goal->tag==Tag::pi || (q.goal->tag==Tag::con && q.goal->name==r[2])) return []{};
        validate(contrary(q,r[2]));
        return [&db,a,r,q=std::move(q)] {
            auto previous=db.rows("SELECT label FROM candidate_queries WHERE owner=? AND question=? "
                                  "AND empty_symbol=?",r);
            string label=previous.empty()?"gap."+a[0]:previous[0][0];
            if (previous.empty()) {
                while (!db.rows("SELECT 1 FROM candidate_queries WHERE owner=? AND label=?",
                                {r[0],label}).empty()) label="x"+label;
            }
            register_candidate(db,r[0],label,q,r[2],true);
        };
    }
    if (op=="candidate-scan" && a.size()==3) return [&db,a] {
        const auto owner=first(db,"SELECT owner FROM candidate_queries WHERE id=?",{a[0]})[0];
        const auto rows=db.rows("SELECT id FROM items WHERE owner=? AND id>? AND id<=? "
                                "ORDER BY id LIMIT "+to_string(page),{owner,a[1],a[2]});
        for (const auto& row:rows) task(db,"candidate-match",a[0]+" "+row[0],true);
        if (rows.size()==page && rows.back()[0]!=a[2])
            task(db,"candidate-scan",a[0]+" "+rows.back()[0]+" "+a[2],true);
    };
    if (op=="candidate-wake" && a.size()==3) return [&db,a] {
        const auto owner=first(db,"SELECT owner FROM items WHERE id=?",{a[0]})[0];
        const auto rows=db.rows("SELECT id FROM candidate_queries WHERE owner=? AND id>? AND id<=? "
                                "ORDER BY id LIMIT "+to_string(page),{owner,a[1],a[2]});
        for (const auto& row:rows) task(db,"candidate-match",row[0]+" "+a[0],true);
        if (rows.size()==page && rows.back()[0]!=a[2])
            task(db,"candidate-wake",a[0]+" "+rows.back()[0]+" "+a[2],true);
    };
    if (op=="candidate-match" && a.size()==2) {
        const auto watch=first(db,"SELECT owner,question,empty_symbol FROM candidate_queries WHERE id=?",{a[0]});
        first(db,"SELECT id FROM items WHERE id=? AND owner=?",{a[1],watch[0]});
        const auto q=record::parse_question(watch[1]);
        const auto b=item(db,a[1]);
        Row proofs;
        if (auto p=finish(b,q)) proofs.insert(proofs.end(),{"witness",record::encode(*p)});
        if (auto p=finish(b,contrary(q,watch[2])))
            proofs.insert(proofs.end(),{"exclusion",record::encode(*p)});
        return [&db,a,job,proofs=std::move(proofs)] {
            for (size_t i=0;i<proofs.size();i+=2)
                db.exec("INSERT INTO candidate_results VALUES(?,?,?,?,?) "
                        "ON CONFLICT(candidate,sense,item) DO NOTHING",
                        {a[0],proofs[i],a[1],to_string(job.id),proofs[i+1]});
        };
    }
    if (op=="candidate-seek" && a.size()==3) {
        const bool negative=a[1]=="exclusion";
        if (!negative && a[1]!="witness") throw std::runtime_error("invalid candidate search direction");
        auto depth=std::stoul(a[2]);
        if (!depth || depth>128) throw std::runtime_error("bad depth");
        if (!db.rows("SELECT 1 FROM candidate_results WHERE candidate=? AND sense=? LIMIT 1",
                     {a[0],a[1]}).empty()) return []{};
        const auto watch=first(db,"SELECT c.owner,c.question,c.empty_symbol,q.deferred "
                                  "FROM candidate_queries c JOIN questions q ON q.name=c.owner WHERE c.id=?",{a[0]});
        auto q=record::parse_question(watch[1]);
        if (!negative) {
            const auto refuted=db.rows("SELECT r.item FROM candidate_results r JOIN items i ON i.id=r.item "
                                       "WHERE r.candidate=? AND r.sense='exclusion' AND i.owner=? "
                                       "ORDER BY r.job",{a[0],watch[0]});
            const auto target=contrary(q,watch[2]);
            for (const auto& r:refuted) {
                // Persisted search marks alone do not justify pruning.
                if (finish(item(db,r[0]),target)) return [&db,a,job,basis=r[0]] {
                    db.exec("INSERT INTO candidate_paused VALUES(?,?,?)",{to_string(job.id),a[0],basis});
                };
            }
        }
        if (negative) q=contrary(std::move(q),watch[2]);
        if (auto proof=seek_goal(q,static_cast<unsigned>(depth),names(watch[3]))) {
            auto p=inspect(*proof,question(db,watch[0]));
            return [&db,job,owner=watch[0],p=std::move(p)] { publish(db,owner,p,job,"",""); };
        }
        return [&db,a,depth,negative] {
            if (depth<128) task(db,"candidate-seek",a[0]+" "+a[1]+" "+to_string(depth*2),negative);
        };
    }
    if (op=="request-root" && a.size()==1) {
        const auto q=opened(question(db,a[0]));
        return [&db,a,goal=record::encode(q),head=key(q,q.goal)] {
            add_request(db,a[0],goal,head);
        };
    }
    if (op=="request-roots" && a.size()==2) return [&db,a] {
        const auto rows=db.rows("SELECT rowid,name FROM questions WHERE rowid>? AND rowid<=? "
                                "ORDER BY rowid LIMIT "+to_string(page),a);
        for (const auto& row:rows) new_root(db,row[1]);
        if (rows.size()==page && rows.back()[0]!=a[1])
            task(db,"request-roots",rows.back()[0]+" "+a[1],true);
    };
    if (op=="request-revisit" && a.size()==2) return [&db,a] {
        const auto rows=db.rows("SELECT id FROM requests WHERE id>? AND id<=? "
                                "ORDER BY id LIMIT "+to_string(page),a);
        const auto hi=first(db,"SELECT coalesce(max(seq),0) FROM active")[0];
        if (hi!="0") for (const auto& row:rows)
            task(db,"request-scan",row[0]+" 0 "+hi+" bound",true);
        if (rows.size()==page && rows.back()[0]!=a[1])
            task(db,"request-revisit",rows.back()[0]+" "+a[1],true);
    };
    if (op=="request-scan" && (a.size()==3 || (a.size()==4 && a[3]=="bound")))
        return [&db,a]{ request_scan(db,a); };
    if (op=="request-wake" && a.size()==3) return [&db,a]{ request_wake(db,a); };
    if (op=="request-feed" && a.size()==3) return [&db,a]{ request_feed(db,a); };
    if (op=="request-route" && (a.size()==2 || (a.size()==3 && a[2]=="bound"))) {
        if (!db.rows("SELECT 1 FROM request_routes WHERE target=? AND rule=?",{a[0],a[1]}).empty())
            return []{};
        const auto req=first(db,"SELECT owner,question FROM requests WHERE id=?",{a[0]});
        first(db,"SELECT seq FROM active WHERE item=? AND owner=? AND need<>''",{a[1],req[0]});
        auto premise=prerequisite(item(db,a[1]),record::parse_question(req[1]));
        if (!premise) return []{};
        return [&db,a,owner=req[0],goal=record::encode(*premise),head=key(*premise,premise->goal),job] {
            const auto input=add_request(db,owner,goal,head);
            const bool first_route=!requested(db,a[1]);
            db.exec("INSERT INTO request_routes VALUES(?,?,?,?) ON CONFLICT(target,rule) DO NOTHING",
                    {a[0],input,a[1],to_string(job.id)});
            if (first_route) {
                const auto hi=first(db,"SELECT max(seq) FROM active")[0];
                task(db,"request-feed",a[1]+" 0 "+hi,true);
            }
        };
    }
    if (op=="catchup" && a.size()==4) return [&db,a]{
        auto policy=first(db,"SELECT policy FROM links WHERE src=? AND dst=? AND enabled=1",{a[0],a[1]})[0];
        auto rows=db.rows("SELECT id,CASE WHEN max(operation='apply') THEN 'apply' "
                           "WHEN max(operation IN ('seek','candidate-seek')) THEN 'seek' "
                          "WHEN max(operation IN ('compose','meet','specialize','suggest')) THEN 'compose' ELSE 'extract' END "
                          "FROM items JOIN uses ON item=id WHERE owner=? AND id>? AND id<=? "
                          "AND operation IN ('apply','extract','seek','compose','candidate-seek','meet','specialize','suggest') "
                          "GROUP BY id ORDER BY id LIMIT "+to_string(page),
                          {a[0],a[2],a[3]});
        for (const auto& r:rows) share(db,a[0],a[1],policy,r[0],r[1]);
        if (rows.size()==page) task(db,"catchup",a[0]+" "+a[1]+" "+rows.back()[0]+" "+a[3]);
    };
    if (op=="backfill" && a.size()==3)
        return [&db,a]{ backlog(db,a[0],a[1],a[2]); };
    if (op=="distill" && a.size()==3) {
        for (size_t i=1;i<3;++i)
            first(db,"SELECT seq FROM inbox WHERE target=? AND item=?",{a[0],a[i]});
        std::vector<Bundle> inputs{item(db,a[1]),item(db,a[2])};
        auto laws=distillation::discover(inputs);
        if (laws.empty()) return []{};
        return [&db,job,a,inputs=std::move(inputs),laws=std::move(laws)]{
            for (const auto& id:publish_laws(db,inputs,laws)) {
                db.exec("INSERT INTO discoveries(job,law) VALUES(?,?)",{to_string(job.id),id});
                task(db,"law",id+" "+a[0],true);
            }
        };
    }
    if (op=="rules" && (a.size()==2 ||
                        (a.size()==3 && (a[2]=="inner" || a[2]=="outer"))))
        return [&db,a]{ rules(db,a[0],a[1],a.size()==3?a[2]:""); };
    if (a.size()!=(op=="seek"?3:2)) throw std::runtime_error("malformed work record");
    if (op=="wake") return [&db,a]{
        auto waits=db.rows("SELECT seq,item FROM active WHERE owner=(SELECT owner FROM active WHERE seq=?) "
                           "AND need='$pi' AND seq>? AND seq<? ORDER BY seq LIMIT "+to_string(page),
                           {a[0],a[1],a[0]});
        for (const auto& r:waits) task(db,"seek",r[1]+" 1 "+a[0],true);
        if (waits.size()==page) task(db,"wake",a[0]+" "+waits.back()[0]);
    };
    if (op=="compare") return [&db,a]{ compare_page(db,a[0],a[1]); };
    if (op=="scan") return [&db,a]{ scan(db,a[0],a[1]); };
    if (op=="distinguish") {
        auto diff=distinguish(item(db,a[1]),item(db,a[0]));
        return [&db,job,a,diff]{ split(db,a[0],a[1],diff,job); };
    }
    if (op=="seed") {
        auto src=first(db,"SELECT bundle FROM sources WHERE id=? AND owner=?", {a[1],a[0]});
        const auto q=question(db,a[0]);
        auto p=inspect(unpack(src[0],record::encode(q)),q);
        return [&db,job,a,p=std::move(p)] { publish(db,a[0],p,job,"",""); };
    }
    if (op=="law") {
        auto q=question(db,a[1]);
        auto candidate=try_import_law(db,a[0],q);
        if (!candidate) return []{};
        auto p=inspect(*candidate,q);
        return [&db,job,a,p=std::move(p)] { publish(db,a[1],p,job,"",""); };
    }
    auto owner=first(db,"SELECT owner FROM items WHERE id=?", {a[0]})[0];
    auto b=item(db,a[0]);
    std::optional<Bundle> out;
    string other;
    if (op=="apply" || op=="compose") {
        other=a[1];
        if (first(db,"SELECT owner FROM items WHERE id=?",{other})[0]!=owner)
            throw std::runtime_error("application across scopes");
        auto x=item(db,other);
        if (op=="compose") {
            auto in=domain(b), result=codomain(x);
            if (!in || !result) return []{};
            auto input=key(b.problem,*in), output=key(x.problem,*result);
            if (input!="*" && output!="*" && input!=output) return []{};
            out=live::compose(b,x);
        } else out=live::apply(b,x);
    } else if (op=="seek") {
        const auto depth=std::stoul(a[1]);
        if (!depth || depth>128) throw std::runtime_error("bad depth");
        auto omit=first(db,"SELECT deferred FROM questions WHERE name=?", {owner});
        std::vector<Bundle> imports;
        for (const auto& row:db.rows(
                "SELECT item FROM active JOIN items ON items.id=active.item "
                "WHERE active.owner=? AND seq<=? AND origin IN ('import','law','compose','repair','meet','specialize','suggest') AND item!=? ORDER BY seq",
                {owner,a[2],a[0]}))
            imports.push_back(item(db,row[0]));
        out=seek_argument(b,static_cast<unsigned>(depth),names(omit[0]),imports);
        if (!out && depth<128) return [&db,a,depth]{
            task(db,"seek",a[0]+" "+to_string(depth*2)+" "+a[2]);
        };
    } else if (op=="import") {
        if (db.rows("SELECT 1 FROM links WHERE src=? AND dst=? AND enabled=1",{owner,a[1]}).empty())
            throw std::runtime_error("missing import authorization");
        owner=a[1];
        out=transfer(b,opened(question(db,owner)));
    } else if (op=="extract") {
        if (a[1]!=owner) throw std::runtime_error("bad extraction owner");
        out=live::extract(b);
    } else throw std::runtime_error("unknown work kind");
    if (!out) return []{};
    auto p=inspect(*out,question(db,owner));
    return [&db,job,owner,a,other,p=std::move(p)] {
        publish(db,owner,p,job,a[0],other);
    };
}

} // namespace

std::vector<Bundle> source_answers(Store& db,const string& owner) {
    const auto raw=record::encode(question(db,owner));
    std::vector<Bundle> out;
    for (const auto& row:db.rows("SELECT bundle FROM answers WHERE owner=? ORDER BY item",{owner})) {
        auto b=unpack(row[0],raw);
        if (record::encode(b.problem)!=raw) throw std::runtime_error("answer question mismatch");
        out.push_back(std::move(b));
    }
    return out;
}

void add(Store& db,const string& name,const string& file,const string& defer,bool compact) {
    if (!valid_name(name)) throw std::runtime_error("expected a question identifier");
    const auto q=record::question(file);
    validate(q);
    const auto omit=names(defer);
    auto remaining=omit;
    const auto base=prefix(record::encode(q));
    auto raw=seeds(q);
    auto is_horn=horn(q);
    if (compact && !is_horn) throw std::runtime_error("compact requires a ground Horn table");
    db.transaction([&]{
        db.exec("INSERT INTO questions VALUES(?,?,?,?,?)",
                {name,record::encode(q),join(omit),is_horn?"1":"0",compact?"1":"0"});
        new_root(db,name);
        for (const auto& b:raw) {
            auto t=b.proof.term;
            if (t->tag==Tag::con && omit.contains(t->name)) {
                remaining.erase(t->name);
                continue;
            }
            db.exec("INSERT INTO sources(owner,bundle) VALUES(?,?)",{name,pack(b,base)});
            task(db,"seed",name+" "+to_string(db.last_id()));
        }
        if (!remaining.empty()) throw std::runtime_error("unknown deferred rule "+*remaining.begin());
    });
}

void link(Store& db,const string& from,const string& to,const string& policy) {
    if (from==to) throw std::runtime_error("self link");
    if (policy!="live" && policy!="after-root" && policy!="instances")
        throw std::runtime_error("unknown sharing policy");
    db.transaction([&]{
        const bool enabled=policy!="after-root" ||
            !db.rows("SELECT 1 FROM answers WHERE owner=? LIMIT 1",{from}).empty();
        auto old=db.rows("SELECT policy FROM links WHERE src=? AND dst=?", {from,to});
        if (!old.empty()) {
            if (old.front()[0]!=policy) throw std::runtime_error("link policy mismatch");
            return;
        }
        db.exec("INSERT INTO links VALUES(?,?,?,?)",{from,to,policy,enabled?"1":"0"});
        if (enabled) catchup(db,from,to);
    });
}

// Immutable versions keep delayed results from reintroducing a withdrawn
// premise. Transfer rechecks against the new signature, including the types
// of every retained declaration. Only the selected child is revised.
void withdraw(Store& db,const string& from,const string& to,const string& givens) {
    if (!valid_name(to)) throw std::runtime_error("invalid new question name");
    auto q=question(db,from);
    const auto original=record::encode(q);
    const auto cut=names(givens);
    if (cut.empty()) throw std::runtime_error("empty withdrawal");
    auto missing=cut;
    std::erase_if(q.signature,[&](const Decl& d){
        return d.assumption && missing.erase(d.name)!=0;
    });
    if (!missing.empty()) throw std::runtime_error("not a given: "+*missing.begin());
    validate(q);
    auto omit=names(first(db,"SELECT deferred FROM questions WHERE name=?", {from})[0]);
    for (const auto& n:cut) omit.erase(n);
    db.transaction([&]{
        db.exec("INSERT INTO questions VALUES(?,?,?,?,0)",
                {to,record::encode(q),join(omit),horn(q)?"1":"0"});
        if (db.pass_enabled(opposition))
            db.exec("INSERT INTO opposition SELECT ?,empty_symbol FROM opposition WHERE owner=?", {to,from});
        new_root(db,to);
        if (db.pass_enabled(candidates)) {
            const auto scope=prefix(record::encode(opened(q)));
            for (const auto& row:db.rows("SELECT label,question,empty_symbol,search_exclusion "
                                        "FROM candidate_queries WHERE owner=? ORDER BY id",{from})) {
                auto sub=record::parse_question(row[1]);
                sub.signature=q.signature;
                if (prefix(record::encode(sub))!=scope) continue;
                try {
                    validate(sub);
                    validate(contrary(sub,row[2]));
                } catch (const Interrupted&) {
                    throw;
                } catch (const std::runtime_error&) {
                    // The candidate type itself mentions a withdrawn declaration.
                    // The old version remains available under its old premises.
                    continue;
                }
                register_candidate(db,to,row[0],sub,row[2],row[3]=="1");
            }
        }
        db.exec("INSERT INTO revisions VALUES(?,?,?)",{to,from,join(cut)});
        db.exec("INSERT INTO links VALUES(?,?,'live',1)",{from,to});
        if (db.pass_enabled(online)) catchup(db,from,to);
        // Existing and late constructions all go through the same transfer
        // check. No client can grant a new axiom by naming a parent.
        for (const auto& r:db.rows("SELECT id,support FROM items WHERE owner=? ORDER BY id",{from})) {
            auto s=names(r[1]);
            if (std::none_of(cut.begin(),cut.end(),[&](const string& n){return s.contains(n);}))
                task(db,"import",r[0]+" "+to,true);
            else if (db.pass_enabled(growth)) task(db,"repair",r[0]+" "+to);
        }
        const auto base=prefix(record::encode(q));
        for (const auto& r:db.rows("SELECT bundle FROM sources WHERE owner=? ORDER BY id",{from})) {
            auto source=unpack(r[0],original);
            if (source.proof.term->tag==Tag::con && cut.contains(source.proof.term->name)) continue;
            source.problem.signature=q.signature;
            db.exec("INSERT INTO sources(owner,bundle) VALUES(?,?)",{to,pack(source,base)});
            task(db,"seed",to+" "+to_string(db.last_id()));
        }
    });
}

void candidate(Store& db,const string& owner,const string& label,const string& file,
               const string& empty,bool search_exclusion) {
    if (!valid_name(label) || !valid_name(empty)) throw std::runtime_error("invalid candidate identifier");
    const auto scope=opened(question(db,owner));
    const auto q=record::question(file);
    if (prefix(record::encode(q))!=prefix(record::encode(scope)))
        throw std::runtime_error("candidate does not have the owner's opened scope");
    validate(q);
    validate(contrary(q,empty));
    enable_candidates(db);
    db.transaction([&]{ register_candidate(db,owner,label,q,empty,search_exclusion); });
}

int deliver_exclusion(Store& db,const string& owner,const string& label,const string& file,const string& path) {
    if (!db.pass_enabled(candidates)) return 2;
    const auto watch=first(db,"SELECT id,question,empty_symbol FROM candidate_queries WHERE owner=? AND label=?",
                           {owner,label});
    const auto q=record::question(file);
    const auto expected=record::encode(contrary(record::parse_question(watch[1]),watch[2]));
    if (record::encode(q)!=expected) throw std::runtime_error("exclusion question mismatch");
    for (const auto& row:db.rows("SELECT bundle FROM candidate_results WHERE candidate=? "
                                 "AND sense='exclusion' ORDER BY job",{watch[0]})) {
        auto b=record::parse_bundle(row[0]);
        if (record::encode(b.problem)!=expected) throw std::runtime_error("exclusion bundle mismatch");
        if (check(q,b.proof).status!=Status::accept) continue;
        write_new_file(path,record::encode(q,b.proof));
        std::cout<<"checked exclusion owner="<<owner<<" candidate="<<label<<'\n';
        return 0;
    }
    std::cerr<<"unresolved no eligible exclusion in this workspace\n";
    return 2;
}

void refine(Store& db,const string& name) {
    db.transaction([&]{
        question(db,name);
        db.exec("UPDATE questions SET compact=0 WHERE name=?",{name});
        for (const auto& r:db.rows("SELECT item,representative FROM folded f JOIN items i ON i.id=f.item "
                                  "WHERE owner=? AND state='pending' ORDER BY item",{name}))
            request_test(db,r[0],r[1]);
    });
}

int run(Store& db,const Budget& b) {
    using Clock=std::chrono::steady_clock;
    const auto start=Clock::now();
    if (!b.until.empty()) question(db,b.until);
    prepare_rule_index(db);
    if (b.compose) db.enable_pass(composition,[&]{
        auto hi=first(db,"SELECT coalesce(max(seq),0) FROM active")[0];
        if (hi!="0") task(db,"backfill",string(composition)+" 0 "+hi);
    });
    if (b.distill) enable_online(db);
    if (b.directed || b.grow) enable_directed(db);
    if (db.pass_enabled(directed)) enable_binding(db);
    if (b.grow) enable_growth(db);
    std::mutex gate;
    std::condition_variable ready;
    std::exception_ptr error;
    string stop;
    long long issued=0,completed=0;
    auto worker=[&] {
        try {
            for (;;) {
                std::optional<Job> job;
                {
                    std::unique_lock lock(gate);
                    if (error || !stop.empty()) return;
                    if (issued>=b.steps) stop="steps";
                    else if (b.ms && std::chrono::duration_cast<std::chrono::milliseconds>(
                                 Clock::now()-start).count()>=b.ms) stop="time";
                    else if (b.bytes && db.bytes()>=b.bytes) stop="space";
                    else if (!b.until.empty() && !db.rows("SELECT 1 FROM answers WHERE owner=? LIMIT 1",
                                                         {b.until}).empty()) stop="answer";
                    if (!stop.empty()) return;
                    job=db.take();
                    if (!job) {
                        if (issued==completed) return;
                        ready.wait(lock);
                        continue;
                    }
                    ++issued;
                }
                Commit publish_delta;
                try {
                    publish_delta=compute(db,*job);
                } catch (const record::Missing& why) {
                    // Repeating a fixed-limit check on every restart can
                    // starve unrelated work. Retain the input and cause.
                    publish_delta=[&db,id=job->id,message=string(why.what())]{
                        db.exec("INSERT INTO blocked VALUES(?,?)",{to_string(id),message});
                    };
                }
                {
                    std::lock_guard lock(gate);
                    if (!db.complete(*job,publish_delta)) throw std::runtime_error("stale live attempt");
                    ++completed;
                    ready.notify_all();
                }
            }
        } catch (...) {
            std::lock_guard lock(gate);
            if (!error) error=std::current_exception();
            ready.notify_all();
        }
    };
    std::vector<std::thread> workers;
    try {
        for (unsigned i=1;i<b.workers;++i) workers.emplace_back(worker);
    } catch (...) {
        {
            std::lock_guard lock(gate);
            error=std::current_exception();
            ready.notify_all();
        }
        for (auto& w:workers) w.join();
        throw;
    }
    worker();
    for (auto& w:workers) w.join();
    if (error) std::rethrow_exception(error);
    std::cout<<"stop="<<(stop.empty()?"idle":stop)<<" issued="<<issued
             <<" completed="<<completed<<" workers="<<b.workers<<'\n';
    show(db,false);
    return 0;
}

// Only the problem owner may designate a contrary. Its mathematical meaning
// stays in the problem signature. An exclusion can never invent a root proof.
void oppose(Store& db,const string& owner,const string& empty) {
    auto q=opened(question(db,owner));
    if (std::none_of(q.signature.begin(),q.signature.end(),[&](const auto& d) {
        return d.name==empty && !d.assumption && !d.body && d.type->tag==Tag::type;
    })) throw std::runtime_error("expected a declared type symbol");
    prepare_rule_index(db);
    enable_directed(db);
    enable_binding(db);
    enable_growth(db);
    enable_candidates(db);
    db.enable_pass(opposition,[&] {
        db.exec("CREATE TABLE opposition(owner TEXT PRIMARY KEY REFERENCES questions,"
                "empty_symbol TEXT NOT NULL)");
    });
    db.transaction([&]{
        db.exec("INSERT INTO opposition VALUES(?,?) ON CONFLICT(owner) DO NOTHING",{owner,empty});
        if (first(db,"SELECT empty_symbol FROM opposition WHERE owner=?",{owner})[0]!=empty)
            throw std::runtime_error("changed contrary");
        for (const auto& r:db.rows("SELECT id FROM requests WHERE owner=? ORDER BY id",{owner}))
            task(db,"oppose",r[0],true);
    });
}

// Export a finite view of checked conditional routes for gap analysis. The
// open slice never grants a theorem. Only "proof" delivers the actual term.
void frontier(Store& db,const string& owner,const string& path) {
    if (!db.pass_enabled(growth)) throw std::runtime_error("growth disabled");
    auto scope=opened(question(db,owner));
    auto root=record::encode(scope);
    auto nodes=db.rows("SELECT id,question FROM requests WHERE owner=? ORDER BY question=? DESC,id",
                      {owner,root});
    if (nodes.empty() || nodes[0][1]!=root) throw std::runtime_error("root not visited");
    std::map<string,size_t> index;
    std::ostringstream out;
    out<<"ipse1 network\nslice "<<nodes.size()<<" \""<<owner<<"\"\n";
    for (size_t i=0;i<nodes.size();++i) {
        const auto& r=nodes[i];
        index.emplace(r[0],i);
        const auto goal=r[1].rfind("\ngoal ");
        out<<"node request "<<r[0]<<" "<<r[1].substr(goal+1,r[1].find('\n',goal+1)-goal-1)<<'\n';
    }
    for (const auto& r:db.rows("SELECT g.id,g.target,g.rule FROM growth_routes g JOIN requests q "
                              "ON q.id=g.target WHERE q.owner=? ORDER BY g.id",{owner})) {
        auto target=index.at(r[1]);
        auto route=specialize(item(db,r[2]),record::parse_question(nodes[target][1]));
        auto args=db.rows("SELECT needed FROM growth_inputs WHERE route=? ORDER BY position",{r[0]});
        if (!route || args.size()!=route->inputs.size()) {
            // A specialization with no inputs must still close the request.
            if (!args.empty() || !finish(item(db,r[2]),record::parse_question(nodes[target][1])))
                throw std::runtime_error("invalid open route");
        }
        out<<"edge "<<target<<" "<<args.size();
        for (size_t j=0;j<args.size();++j) {
            auto slot=index.at(args[j][0]);
            if (record::encode(route->inputs[j])!=nodes[slot][1])
                throw std::runtime_error("changed open input");
            out<<" "<<slot;
        }
        out<<" - route "<<r[0]<<'\n';
    }
    for (size_t i=0;i<nodes.size();++i) {
        auto target=record::parse_question(nodes[i][1]);
        auto head=target.goal->tag==Tag::pi?"$pi":key(target,target.goal);
        for (auto& r:db.rows("SELECT id FROM items WHERE owner=? AND (head=? OR head='*' OR ?='*') "
                             "ORDER BY id",{owner,head,head})) {
            if (!finish(item(db,r[0]),target)) continue;
            out<<"edge "<<i<<" 0 - item "<<r[0]<<'\n';
            break;
        }
    }
    out<<"open\nend\n";
    write_new_file(path,out.str());
}

void methods(Store& db,const string& owner,const string& file,bool load) {
    question(db,owner);
    const string header="ipse1 network\nslice 1 \"methods\"\nnode untrusted\nopen\nend\n";
    const string marker="data method ";
    if (!load) {
        if (!db.pass_enabled(growth)) throw std::runtime_error("growth disabled");
        string data=header;
        for (auto& row:db.rows("SELECT pattern FROM methods WHERE owner=? ORDER BY pattern",{owner}))
            data+=marker+row[0]+"\n";
        if (data==header) throw std::runtime_error("no methods");
        write_new_file(file,data);
        return;
    }
    std::ifstream in(file);
    string head(header.size(),' ');
    if (!in.read(head.data(),head.size()) || head!=header) throw std::runtime_error("method header");
    Row patterns;
    for (string line;std::getline(in,line);) {
        if (patterns.size()>=4096 || line.size()>4096 || !line.starts_with(marker))
            throw std::runtime_error("invalid method file");
        validate_method(line.substr(marker.size()));
        patterns.push_back(line.substr(marker.size()));
    }
    if (!in.eof() || patterns.empty()) throw std::runtime_error("missing methods");
    prepare_rule_index(db);
    enable_directed(db);
    enable_binding(db);
    enable_growth(db);
    db.transaction([&]{for (const auto& p:patterns) add_method(db,owner,p,"");});
}

void show(Store& db,bool trace) {
    const auto stats=first(db,"SELECT (SELECT count(*) FROM attempts),"
                             "(SELECT count(*) FROM attempts WHERE state='interrupted'),"
                             "(SELECT count(*) FROM jobs WHERE state='ready'),"
                             "(SELECT count(*) FROM jobs WHERE state='running'),"
                             "(SELECT count(*) FROM distinctions),"
                             "(SELECT count(*) FROM folded WHERE state='pending'),"
                             "(SELECT count(*) FROM blocked)");
    std::cout<<"attempts="<<stats[0]<<" interrupted="<<stats[1]<<" ready="<<stats[2]
             <<" running="<<stats[3]<<" splits="<<stats[4]<<" pending="<<stats[5]<<" blocked="<<stats[6]<<'\n';
    for (const auto& r:db.rows("SELECT name,(SELECT count(*) FROM answers WHERE owner=name),"
                              "(SELECT count(*) FROM items WHERE owner=name) FROM questions ORDER BY name"))
        std::cout<<"question="<<r[0]<<" candidates="<<r[1]<<" items="<<r[2]<<'\n';
    if (db.pass_enabled(growth)) {
        std::cout<<"enabled="<<growth<<'\n';
        if (trace) for (auto& r:db.rows("SELECT id,target,rule FROM growth_waits ORDER BY id"))
            std::cout<<"waiting="<<r[0]<<" target="<<r[1]<<" rule="<<r[2]<<'\n';
        if (trace) for (auto& r:db.rows("SELECT id,owner,pattern,source FROM methods ORDER BY id"))
            std::cout<<"method="<<r[0]<<" owner="<<r[1]<<" plan=["<<r[2]<<"] source="<<r[3]<<'\n';
        if (trace) for (const auto& r:db.rows("SELECT a.id,a.target,a.rule,a.job,i.position,i.needed "
                "FROM growth_routes a LEFT JOIN growth_inputs i ON a.id=i.route ORDER BY a.id,i.position"))
            std::cout<<"growth="<<r[0]<<" target="<<r[1]<<" rule="<<r[2]<<" job="<<r[3]
                     <<" position="<<r[4]<<" needs="<<r[5]<<'\n';
    }
    if (db.pass_enabled(composition)) std::cout<<"enabled="<<composition<<'\n';
    if (db.pass_enabled(online)) {
        std::cout<<"enabled="<<online<<'\n';
        if (trace) for (const auto& r:db.rows("SELECT law,job,payload FROM discoveries "
                "JOIN jobs ON jobs.id=job ORDER BY job,law"))
            std::cout<<"discovered="<<r[0]<<" job="<<r[1]<<" target_inputs=["<<r[2]<<"]\n";
    }
    if (db.pass_enabled(directed)) {
        std::cout<<"enabled="<<directed<<'\n';
        if (trace) {
            for (const auto& r:db.rows("SELECT id,owner,question FROM requests ORDER BY id")) {
                const auto goal=r[2].rfind("\ngoal ");
                std::cout<<"request="<<r[0]<<" owner="<<r[1]<<" "
                         <<r[2].substr(goal+1,r[2].find('\n',goal+1)-goal-1)<<'\n';
            }
            for (const auto& r:db.rows("SELECT target,premise,rule,job FROM request_routes ORDER BY job"))
                std::cout<<"route="<<r[0]<<" premise="<<r[1]<<" rule="<<r[2]<<" job="<<r[3]<<'\n';
            if (db.pass_enabled(binding)) for (const auto& r:db.rows(
                    "SELECT d.target,d.rule,d.input,d.job,j.state,coalesce(u.item,''),coalesce(b.reason,'') "
                    "FROM request_dispatch d JOIN jobs j ON j.id=d.job "
                    "LEFT JOIN uses u ON u.job=d.job LEFT JOIN blocked b ON b.job=d.job "
                    "ORDER BY d.job,d.target")) {
                std::cout<<"dispatch="<<r[3]<<" target="<<r[0]<<" rule="<<r[1]<<" input="<<r[2];
                if (!r[5].empty()) std::cout<<" checked="<<r[5];
                else if (!r[6].empty()) std::cout<<" unresolved=["<<r[6]<<"]";
                else std::cout<<" state="<<(r[4]=="done"?"no-fill":r[4]);
                std::cout<<'\n';
            }
        }
    }
    if (db.pass_enabled(candidates)) {
        for (const auto& r:db.rows(
                "SELECT id,owner,label,"
                "EXISTS(SELECT 1 FROM candidate_results WHERE candidate=q.id AND sense='witness'),"
                "EXISTS(SELECT 1 FROM candidate_results WHERE candidate=q.id AND sense='exclusion') "
                "FROM candidate_queries q ORDER BY id")) {
            const auto state=r[4]=="1"?(r[3]=="1"?"conflict":"excluded"):(r[3]=="1"?"witness":"unresolved");
            std::cout<<"candidate="<<r[0]<<" owner="<<r[1]<<" label="<<r[2]<<" state="<<state<<'\n';
        }
        if (trace) {
            for (const auto& r:db.rows("SELECT candidate,sense,item,job FROM candidate_results ORDER BY job,sense"))
                std::cout<<"candidate_result="<<r[0]<<" sense="<<r[1]<<" item="<<r[2]<<" job="<<r[3]<<'\n';
            for (const auto& r:db.rows("SELECT candidate,exclusion,job FROM candidate_paused ORDER BY job"))
                std::cout<<"candidate_pause="<<r[0]<<" exclusion="<<r[1]<<" job="<<r[2]<<'\n';
            for (const auto& r:db.rows("SELECT id,kind,payload,state FROM jobs WHERE state!='done' "
                                       "AND kind IN ('candidate-seek','candidate-scan','candidate-wake','candidate-match') "
                                       "ORDER BY id"))
                std::cout<<"candidate_job="<<r[0]<<" kind="<<r[1]<<" arguments=["<<r[2]<<"] state="<<r[3]<<'\n';
        }
    }
    if (!trace) return;
    for (const auto& r:db.rows("SELECT id,payload,state FROM jobs WHERE kind='backfill' "
                               "AND state!='done' ORDER BY id"))
        std::cout<<"backfill_job="<<r[0]<<" pass_cursor_limit=["<<r[1]<<"] state="<<r[2]<<'\n';
    for (const auto& r:db.rows("SELECT id,payload,state FROM jobs WHERE kind='law' ORDER BY id"))
        std::cout<<"law_job="<<r[0]<<" request=["<<r[1]<<"] state="<<r[2]<<'\n';
    for (const auto& r:db.rows("SELECT job,reason FROM blocked ORDER BY job"))
        std::cout<<"blocked="<<r[0]<<" unresolved="<<r[1]<<'\n';
    for (const auto& r:db.rows(
            "SELECT i.id,i.owner,i.origin,i.left_id,i.right_id,i.head,i.need,i.support,i.job,"
            "a.seq,f.state,f.cause,s.item FROM items i LEFT JOIN active a ON a.item=i.id "
            "LEFT JOIN folded f ON f.item=i.id LEFT JOIN answers s ON s.item=i.id ORDER BY i.id"))
        std::cout<<"item="<<r[0]<<" owner="<<r[1]<<" via="<<r[2]<<" left="<<r[3]<<" right="<<r[4]
                 <<" head="<<r[5]<<" need="<<r[6]<<" support=["<<r[7]<<"] job="<<r[8]
                 <<" activation="<<r[9]<<" fold="<<r[10]<<" split="<<r[11]<<" answer="<<r[12]<<'\n';
    for (const auto& r:db.rows("SELECT id,owner,old_item,new_item,keep,lost,job FROM distinctions ORDER BY id"))
        std::cout<<"split="<<r[0]<<" owner="<<r[1]<<" old="<<r[2]<<" new="<<r[3]
                 <<" retain=["<<r[4]<<"] lost="<<r[5]<<" job="<<r[6]<<'\n';
}

int deliver(Store& db,const string& name,const string& file,const string& path,const string& avoid) {
    auto q=record::question(file);
    validate(q);
    auto original=question(db,name);
    if (record::encode(original)!=record::encode(q))
        throw std::runtime_error("question mismatch");
    auto skip=names(avoid);
    auto unknown=skip;
    for (const auto& decl:q.signature) unknown.erase(decl.name);
    for (size_t i=0;i<q.context.size();++i) unknown.erase("#"+to_string(i));
    if (!unknown.empty()) throw std::runtime_error("unknown avoided input: "+*unknown.begin());
    for (const auto& r:db.rows("SELECT a.item,a.bundle FROM answers a JOIN items i ON i.id=a.item "
                              "WHERE a.owner=? ORDER BY i.cost,i.id",{name})) {
        auto b=unpack(r[1],record::encode(q));
        if (record::encode(b.problem)!=record::encode(q)) throw std::runtime_error("answer mismatch");
        auto deps=names(support(b));
        if (std::any_of(skip.begin(),skip.end(),[&](const string& x){return deps.contains(x);})) continue;
        const auto proof=record::encode(q,b.proof);
        write_new_file(path,proof);
        std::cout<<"proved question="<<name<<" item="<<r[0]<<" support=["<<join(deps)<<"]\n";
        return 0;
    }
    std::cerr<<"unresolved no eligible proof in this workspace\n";
    return 2;
}
} // namespace ipse::live
