// Bounded search outside the kernel. Every success is a closed proof
// candidate for an independently frozen question. No original proof input.
#include "dyadic.hpp"
#include "terms.hpp"
#include <charconv>
#include <iostream>
#include <optional>

namespace {
using namespace residual;

struct Bound { T low,high,p; };
Bound sum(Bound a,Bound b) {
    return {add(a.low,b.low),add(a.high,b.high),
            c("AddLe")(a.low,b.low,a.high,b.high,a.p,b.p)};
}
Bound trans(Bound a,Bound b) {
    if (!same(a.high,b.low)) throw std::logic_error("disconnected bounds");
    return {a.low,b.high,c("LeTrans")(a.low,a.high,b.high,a.p,b.p)};
}

// Each summand of the right hand side is a distinct resource. For each
// subset, retain a proof for each ordered pair of points it connects.
using Table=std::map<std::pair<string,string>,Bound>;
void seed(Table& out,Bound b) {
    auto t=b.low;
    if (binary(t,mx)) {
        auto x=lhs(t), y=rhs(t);
        seed(out,trans({x,t,c("MaxLeft")(x,y)},b));
        seed(out,trans({y,t,c("MaxRight")(x,y)},b));
    } else if (binary(t,dist)) {
        auto x=lhs(t), y=rhs(t);
        out[{show(x),show(y)}]=b;
        out[{show(y),show(x)}]={dist(y,x),b.high,
            c("LeReplaceLeft")(t,dist(y,x),b.high,c("DistanceSymmetry")(x,y),b.p)};
    }
}
struct Paths {
    vector<Table> facts;
    size_t& work;
    void tick() {
        if (++work>200000) throw record::Missing("subset search limit");
    }
    Paths(T cap,size_t& ticks): work(ticks) {
        vector<T> atoms;
        summands(cap,atoms);
        if (atoms.size()>10) throw record::Missing("summand limit");
        facts.resize(1u<<atoms.size());
        for (unsigned i=0;i<atoms.size();++i)
            seed(facts[1u<<i],{atoms[i],atoms[i],c("LeRefl")(atoms[i])});
        for (unsigned s=1;s<facts.size();++s)
            for (unsigned u=(s-1)&s;u;u=(u-1)&s)
                for (auto& [xy,a]:facts[u]) for (auto& [yz,b]:facts[s^u]) {
                    tick();
                    auto xz=std::make_pair(xy.first,yz.second);
                    if (xy.second!=yz.first || facts[s].contains(xz)) continue;
                    auto x=lhs(a.low),y=rhs(a.low),z=rhs(b.low);
                    auto combined=sum(a,b);
                    Bound triangle{dist(x,z),combined.low,c("DistanceTriangle")(x,y,z)};
                    facts[s].emplace(xz,trans(triangle,combined));
                }
    }
    std::optional<Bound> fit(T goal,unsigned s) {
        tick();
        if (binary(goal,dist)) {
            auto& table=facts[s];
            auto it=table.find({show(lhs(goal)),show(rhs(goal))});
            if (it!=table.end()) return it->second;
        } else if (binary(goal,add)) {
            for (unsigned u=(s-1)&s;u;u=(u-1)&s)
                if (auto a=fit(lhs(goal),u))
                    if (auto b=fit(rhs(goal),s^u)) return sum(*a,*b);
        }
        return {};
    }
};

std::optional<Bound> fit_with_slack(Paths& paths,T goal,T cap) {
    unsigned all=static_cast<unsigned>(paths.facts.size()-1);
    if (auto b=paths.fit(goal,all)) return b;
    vector<T> atoms;
    summands(cap,atoms);
    for (unsigned s=(all-1)&all;s;s=(s-1)&all) {
        auto b=paths.fit(goal,s);
        if (!b) continue;
        for (unsigned i=0;i<atoms.size();++i) if (!(s&(1u<<i))) {
            auto p=nonneg(atoms[i]);
            if (!p) return {};
            auto extra=sum(*b,{zero,atoms[i],p});
            b=Bound{goal,extra.high,ordered::left(remove_zero(goal),extra.high,extra.p)};
        }
        return b;
    }
    return {};
}

// Split a maximum with compound arms before assigning individual path
// segments. A choice pays for one entire arm, with its own multiplicities.
vector<Bound> choices(T x) {
    vector<Bound> out;
    if (binary(x,add)) {
        auto a=choices(lhs(x)),b=choices(rhs(x));
        for (auto i:a) for (auto j:b) {
            if (out.size()>=1024) throw record::Missing("branch limit");
            out.push_back(sum(i,j));
        }
    } else if (binary(x,mx) && (binary(lhs(x),add)||binary(rhs(x),add))) {
        for (auto side:{"MaxLeft","MaxRight"}) {
            auto arm=string(side)=="MaxLeft"?lhs(x):rhs(x);
            for (auto& b:choices(arm))
                out.push_back(trans(b,{arm,x,c(side)(lhs(x),rhs(x))}));
        }
    } else out.push_back({x,x,c("LeRefl")(x)});
    return out;
}

T upper(const Task& t,T correction) {
    auto cap=add(t.budget,correction);
    auto n=std::max(dyadic::depth(t.left),dyadic::depth(cap));
    auto a=dyadic::scale(t.left,n), b=dyadic::scale(cap,n);
    size_t work=0;
    std::set<vector<string>> seen;
    auto options=choices(b.to);
    auto width=[](const Bound& option) {
        vector<T> atoms;
        summands(option.low,atoms);
        return atoms.size();
    };
    std::stable_sort(options.begin(),options.end(),[&](const Bound& x,const Bound& y){
        return width(x)<width(y);
    });
    for (auto& option:options) {
        vector<T> atoms;
        summands(option.low,atoms);
        if (atoms.size()>10) continue;
        vector<string> keys;
        for (auto x:atoms) keys.push_back(show(x));
        std::sort(keys.begin(),keys.end());
        if (!seen.insert(keys).second) continue;
        Paths paths(option.low,work);
        auto bound=fit_with_slack(paths,a.to,option.low);
        if (!bound) continue;
        auto reorder=dyadic::permutation(bound->high,option.low);
        auto l=ordered::left(reverse(a),bound->high,bound->p);
        auto p=ordered::right(a.from,reorder,l);
        if (!same(option.low,option.high))
            p=c("LeTrans")(a.from,option.low,option.high,p,option.p);
        p=ordered::right(a.from,reverse(b),p);
        return wrap(t.points,dyadic::unscale(t.left,cap,n,p),Tag::lam);
    }
    return {};
}

// Work from potential lower witnesses. Solve L(w)=B(w)+r by common
// summand cancellation. Failure to find r in this fragment is inconclusive.
T difference(T a,T b,unsigned scale) {
    vector<T> left,right;
    summands(a,left); summands(b,right);
    for (auto& x:right) {
        auto it=std::find_if(left.begin(),left.end(),[&](T y){return same(x,y);});
        if (it==left.end()) return {};
        left.erase(it);
    }
    while (scale && !left.empty() && left.size()%2==0) {
        vector<T> reduced;
        for (size_t i=0;i<left.size() && same(left[i],left[i+1]);i+=2)
            reduced.push_back(left[i]);
        if (reduced.size()*2!=left.size()) break;
        left=std::move(reduced);
        --scale;
    }
    T rest=zero;
    for (auto i=left.rbegin();i!=left.rend();++i)
        rest=same(rest,zero) ? *i : add(*i,rest);
    if (!left.empty()) for (unsigned i=0;i<scale;++i) rest=half(rest);
    return rest;
}

// A rule may be needed by the input expression even with a cost-zero
// witness. Take the ordered transitive closure of the actual proof.
void keep_dependencies(Proof& p) {
    std::set<string> used;
    auto mark=[&](auto& self,T e)->void {
        if (!e) return;
        if (e->tag==Tag::con) used.insert(e->name);
        self(self,e->left); self(self,e->right);
    };
    mark(mark,p.term);
    for (auto it=p.defs.rbegin();it!=p.defs.rend();++it)
        if (used.contains(it->name)) {
            mark(mark,it->type);
            mark(mark,it->body);
        }
    std::erase_if(p.defs,[&](const Decl& d){return !used.contains(d.name);});
}

Proof package(const Task& t,T r,const Env& w,T bound,T equality,T vanishing) {
    Proof p;
    ordered_lemmas(p);
    const auto fn=wrap(t.visible,R);
    p.defs.push_back({"Correction",fn,wrap(t.visible,r,Tag::lam)});
    T pack=v("deliver")(c("Correction"));
    for (const auto& x:t.hidden) {
        auto name="Choice"+x.name;
        p.defs.push_back({name,fn,wrap(t.visible,w.at(x.name),Tag::lam)});
        pack=pack(c(name));
    }

    // Any uniform upper bound also holds on the selected instance.
    // Cancel its common budget against the attained equality.
    auto s=v("s"), sample=sub(t.left,w), cap=sub(t.budget,w);
    auto all=wrap(t.hidden,le(t.left,add(t.budget,s)));
    auto at_sample=specialize(v("all"),t.hidden,w);
    auto tight=specialize(c("Attained"),t.visible);
    auto compared=c("LeReplaceLeft")(sample,add(cap,r),add(cap,s),tight,at_sample);
    auto least=wrap(t.visible,lam("s",R,lam("all",all,c("CancelLeft")(cap,r,s,compared))),Tag::lam);

    auto van=specialize(specialize(c("Vanishes"),t.visible),t.dropped);
    auto remove=then(lift(add,refl(t.budget),{r,zero,van}),remove_zero(t.budget));
    auto recovered=c("LeReplaceRight")(t.left,add(t.budget,r),t.budget,remove.proof,
                                        specialize(v("bound"),t.points));
    auto restore=lam("bound",t.upper(r),wrap(t.points,wrap(t.dropped,recovered,Tag::lam),Tag::lam));

    p.defs.push_back({"Upper",t.upper(r),bound});
    p.defs.push_back({"Attained",t.tight(r,w),wrap(t.visible,equality,Tag::lam)});
    p.defs.push_back({"Least",t.least(r),least});
    p.defs.push_back({"Nonnegative",t.positive(r),wrap(t.visible,nonneg(r),Tag::lam)});
    p.defs.push_back({"Vanishes",t.vanishes(r),wrap(t.visible,wrap(t.dropped,vanishing,Tag::lam),Tag::lam)});
    p.defs.push_back({"Recover",arrow(t.upper(r),t.original),restore});

    p.term=lam("deliver",t.goal()->left,
        pack(c("Upper"),c("Attained"),c("Least"),c("Nonnegative"),c("Vanishes"),c("Recover")));
    keep_dependencies(p);
    return p;
}

struct Search {
    const Task& t;
    size_t attempts=0,candidates=0;
    unsigned found_cost=0;
    T correction;
    Env w;
    std::set<string> tried;
    Relations equalities;
    Terms terms;
    Search(const Task& task,const Problem& q,const string& omit):
        t(task),equalities(closure(t)),terms(q,t,omit) {}
    std::optional<Proof> visit(size_t depth,unsigned cost) {
        if (depth<t.hidden.size()) {
            for (unsigned i=0;i<=cost;++i) {
                if (depth+1==t.hidden.size() && i!=cost) continue;
                for (auto& point:terms.layers[i]) {
                    w[t.hidden[depth].name]=point.expr;
                    if (auto p=visit(depth+1,cost-i)) return p;
                }
            }
            return {};
        }
        if (cost) return {};
        if (++attempts>4096) throw record::Missing("instantiation budget");
        auto left=sub(t.left,w),right=sub(t.budget,w);
        unsigned n=std::max(dyadic::depth(left),dyadic::depth(right));
        if (n>Terms::limit) throw record::Missing("scale limit");
        auto sample=dyadic::sample(left,n);
        if (!sample) return {};
        auto budget=dyadic::sample(right,n);
        if (!budget) return {};
        auto r=difference(sample->to,budget->to,n);
        if (!r) return {};
        if (!nonneg(r) || !tried.insert(show(r)).second) return {};
        auto vanish=norm(r,equalities);
        if (!same(vanish.to,zero)) return {};
        ++candidates;
        auto bound=upper(t,r);
        if (!bound) return {};
        // The same term must be both feasible for all points and tight on
        // the independently enumerated tuple. Cancel the common scale.
        auto full=add(right,r);
        auto whole=dyadic::sample(full,n);
        if (!whole || !same(sample->to,whole->to)) return {};
        auto hit=dyadic::restore(left,full,n,then(*sample,reverse(*whole)));
        correction=r;
        return package(t,r,w,bound,hit.proof,vanish.proof);
    }
    std::optional<Proof> find(unsigned budget) {
        for (unsigned cost=0;cost<=budget;++cost) {
            if (cost) terms.grow();
            if (auto p=visit(0,cost)) {
                found_cost=cost;
                return p;
            }
        }
        return {};
    }
};

int run(int argc,char** argv) {
    if (argc<4 || argc>6) throw std::runtime_error("search OLD.question FROZEN.question OUTPUT_PREFIX [COST [OMIT]]");
    unsigned budget=Terms::limit;
    if (argc>=5) {
        string s=argv[4];
        auto [ptr,ec]=std::from_chars(s.data(),s.data()+s.size(),budget);
        if (ec!=std::errc{} || ptr!=s.data()+s.size() || budget>Terms::limit)
            throw std::runtime_error("invalid cost limit");
    }
    auto old=record::question(argv[1]), target=record::question(argv[2]);
    Task t(old);
    if (t.points.size()>12) throw record::Missing("point limit");
    string omit=argc==6?argv[5]:"";
    if (argc==6 && !std::set<string>{"Zero","Neg","Half","Add","reuse"}.contains(omit))
        throw std::runtime_error("unknown constructor to omit");
    Search search(t,old,omit);
    auto proof=search.find(budget);
    auto counts=[&]{
        std::cout<<"instances="<<search.attempts<<" candidates="<<search.candidates<<'\n';
    };
    if (!proof) {
        counts();
        throw record::Missing("no certificate in finite search");
    }
    auto result=check(target,*proof);
    if (result.status!=Status::accept) throw record::Missing(result.diagnostic);
    auto name=string(argv[3]);
    record::save(name+".proof",record::encode(target,*proof));
    // The second check must import Upper from the accepted joint proof.
    Proof recovered;
    for (const auto& d:proof->defs)
        if (d.name=="Vanishes" || d.name=="Recover")
            recovered.defs.push_back(d);
    recovered.term=c("Recover")(c("Upper"));
    record::save(name+".recover",record::encode(old,recovered));
    std::cout<<"correction="<<show(search.correction)<<" witness=";
    for (const auto& x:t.hidden) std::cout<<show(v(x.name))<<"->"<<show(search.w.at(x.name))<<" ";
    std::cout<<"cost="<<search.found_cost<<" ";
    counts();
    std::cout<<"checked steps="<<result.steps<<" nodes="<<result.nodes<<'\n';
    return 0;
}
}
int main(int argc,char** argv) try { return run(argc,argv); }
catch (const horos::record::Missing& e) { std::cerr<<"unresolved "<<e.what()<<'\n'; return 2; }
catch (const std::exception& e) { std::cerr<<"error "<<e.what()<<'\n'; return 1; }
