#include "growth.hpp"
#include <map>

// Nothing here extends the logic. Proposals just build applications and
// abstractions in the consumer's scope. Both ends are checked again.
namespace ipse::live {
namespace {
using std::string;
using Subst = std::map<string,T>;
using Slots = std::set<string>;

struct Spine {
    std::vector<Binding> args;
    Slots variables;
    T result;
    explicit Spine(const Bundle& b) : result(b.problem.goal) {
        while (result->tag==Tag::pi) {
            if (!variables.insert(result->name).second)
                throw Interrupted("noncanonical telescope");
            args.push_back({result->name,result->left});
            result=result->right;
        }
    }
};

bool equal(T a, T b) {
    if (!a || !b) return !a && !b;
    return a->tag==b->tag && a->name==b->name && equal(a->left,b->left) &&
        equal(a->right,b->right);
}

// One-way first-order matching only. A target variable is rigid.
bool match(T pattern, T value, const Slots& vars, Subst& chosen) {
    if (pattern->tag==Tag::var && vars.contains(pattern->name)) {
        auto [i,fresh]=chosen.emplace(pattern->name,value);
        return fresh || equal(i->second,value);
    }
    if (pattern->tag!=Tag::app || value->tag!=Tag::app) return equal(pattern,value);
    return match(pattern->left,value->left,vars,chosen) &&
           match(pattern->right,value->right,vars,chosen);
}

// Only substitute into first-order domains. Dependent higher-order arguments
// continue through the ordinary sequential binding path.
T instantiate(T term, const Slots& vars, const Subst& chosen) {
    if (term->tag==Tag::var && vars.contains(term->name)) {
        auto i=chosen.find(term->name);
        return i==chosen.end()?T{}:i->second;
    }
    if (!term->right) return term;
    auto left=instantiate(term->left,vars,chosen);
    auto right=instantiate(term->right,vars,chosen);
    if (!left || !right) return {};
    return make(term->tag,term->name,left,right);
}

struct Frame {
    Problem target;
    std::vector<Binding> holes;
    Slots avoid;
    explicit Frame(const Problem& p) : target(p) {
        for (const auto& b:p.context) avoid.insert(b.name);
    }
    T need(T ty) {
        // Propose diagonal use of identical obligations, never discard the
        // unshared source. Type equality alone does not equate two witnesses.
        for (const auto& h:holes) if (equal(h.type,ty)) return v(h.name);
        auto n=holes.size();
        string name;
        do name="arg"+std::to_string(n++); while (!avoid.insert(name).second);
        holes.push_back({name,ty});
        return v(name);
    }
    std::optional<Route> finish(T term) {
        Route out{{target,{{},term}},{}};
        for (auto& h:holes) {
            auto p=target;
            p.goal=h.type;
            out.inputs.push_back(std::move(p));
        }
        for (auto i=holes.rbegin();i!=holes.rend();++i) {
            out.function.problem.goal=pi(i->name,i->type,out.function.problem.goal);
            out.function.proof.term=lam(i->name,i->type,out.function.proof.term);
        }
        const auto verdict=check(out.function.problem,out.function.proof);
        if (verdict.status==Status::abort) throw Interrupted(verdict.diagnostic);
        if (verdict.status!=Status::accept) return {};
        return out;
    }
};

std::optional<Bundle> local(const Bundle& rule,const Problem& goal) {
    auto b=transfer(rule,goal);
    if (!b || !b->proof.defs.empty()) return {};
    // transfer() freshens every binder away from all local slots.
    return b;
}
}

std::optional<Route> specialize(const Bundle& rule,const Problem& goal,
                                bool* waiting,const Bundle* hint) {
    auto b=local(rule,goal);
    if (!b) return {};
    const Spine f(*b);
    if (f.args.empty()) return {};
    Subst chosen;
    if (!match(f.result,goal.goal,f.variables,chosen)) return {};
    if (hint) {
        // Only borrow the shape of an unfilled offer. Never assume that its
        // conclusion is true. All substituted obligations remain in the result.
        auto h=local(*hint,goal);
        if (!h) return {};
        Spine producer(*h);
        if (!instantiate(producer.result,producer.variables,{})) return {};
        bool matched=false;
        for (const auto& slot:f.args) {
            if (slot.type->tag!=Tag::app) continue;
            auto attempt=chosen;
            if (match(slot.type,producer.result,f.variables,attempt) && attempt.size()>chosen.size()) {
                chosen=std::move(attempt);
                matched=true;
                break;
            }
        }
        if (!matched) return {};
    }
    Frame frame(goal);
    T term=b->proof.term;
    for (const auto& slot:f.args) {
        auto it=chosen.find(slot.name);
        if (it!=chosen.end()) term=app(term,it->second);
        else {
            auto ty=instantiate(slot.type,f.variables,chosen);
            if (!ty) {
                if (waiting) *waiting=true;
                return {};
            }
            term=app(term,frame.need(ty));
        }
    }
    return frame.finish(term);
}

std::optional<Route> meet(const Bundle& outer,const Bundle& inner,
                          std::size_t index,const Problem& goal) {
    auto f=local(outer,goal), g=local(inner,goal);
    if (!f || !g) return {};
    Spine a(*f), b(*g);
    if (index>=a.args.size()) return {};
    Frame frame(goal);
    auto term=f->proof.term;
    for (std::size_t i=0;i<a.args.size();++i) {
        if (i!=index) term=app(term,frame.need(a.args[i].type));
        else {
            auto sub=g->proof.term;
            for (const auto& h:b.args) sub=app(sub,frame.need(h.type));
            term=app(term,sub);
        }
    }
    return frame.finish(term);
}
}
