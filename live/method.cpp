#include "growth.hpp"
#include "explore/extract.hpp"
#include <sstream>

// A method keeps application order and shared positions only. No source
// symbol, axiom, type, or proof can enter a different environment through it.
namespace ipse::live {
namespace {
using std::string;
using std::vector;
struct Step {
    char source;
    unsigned index, arity;
};
struct Method {
    unsigned binders=0;
    vector<Step> steps;
    string encode() const {
        string s=std::to_string(binders);
        for (auto t:steps)
            s+=" "+string(1,t.source)+std::to_string(t.index)+" "+std::to_string(t.arity);
        return s;
    }
};
Method parse(const string& input) {
    std::istringstream in(input);
    Method method;
    Step t{};
    unsigned pending=1, slots=0, calls=0;
    if (!(in>>method.binders) || method.binders>32) throw std::runtime_error("method arity");
    while (pending) {
        if (method.steps.size()>=128 || !(in>>t.source>>t.index>>t.arity) || t.arity>32)
            throw std::runtime_error("incomplete or oversized method");
        if (t.source=='b' && t.index<method.binders && !t.arity) {}
        else if (t.source=='s' && t.index<=slots) {
            if (t.index==slots) ++slots;
            if (t.arity) ++calls;
        } else throw std::runtime_error("invalid method slot");
        pending=pending-1+t.arity;
        method.steps.push_back(t);
    }
    if (calls<2 || method.encode()!=input) throw std::runtime_error("invalid method");
    return method;
}

struct Replay {
    const Problem& q;
    const Method& method;
    const std::set<string>& omit;
    vector<Binding> binders, needs;
    vector<string> chosen;
    unsigned remaining=8192;
    std::optional<Bundle> found;

    // Pop one obligation. Selecting a function pushes its own input
    // obligations, so repeated steps must agree before an answer exists.
    bool run(std::size_t i) {
        if (needs.empty()) {
            if (i!=method.steps.size()) return false;
            T term=needs_result();
            for (auto it=binders.rbegin();it!=binders.rend();++it)
                term=lam(it->name,it->type,term);
            const auto result=check(q,{{},term});
            if (result.status==Status::abort) throw Interrupted(result.diagnostic);
            if (result.status!=Status::accept) return false;
            found=Bundle{q,{{},term}};
            return true;
        }
        auto wanted=needs.back();
        needs.pop_back();
        const auto& step=method.steps.at(i);
        if (step.source=='b') {
            if (extraction::same(binders[step.index].type,wanted.type) && run(i+1)) return true;
        } else for (const auto& d:q.signature) {
            if (!remaining--) throw Interrupted("method matching budget");
            if (omit.contains(d.name) || (step.index<chosen.size() && d.name!=chosen[step.index]))
                continue;
            T t=d.type;
            vector<Binding> args;
            while (t->tag==Tag::pi && args.size()<step.arity) {
                args.push_back({t->name,t->left});
                t=t->right;
            }
            if (args.size()!=step.arity || !extraction::same(t,wanted.type)) continue;
            bool fresh=step.index==chosen.size();
            if (fresh) chosen.push_back(d.name);
            needs.insert(needs.end(),args.rbegin(),args.rend());
            if (run(i+1)) return true;
            needs.resize(needs.size()-args.size());
            if (fresh) chosen.pop_back();
        }
        needs.push_back(wanted);
        return false;
    }
    T needs_result() const {
        vector<T> values;
        for (auto it=method.steps.rbegin();it!=method.steps.rend();++it) {
            auto term=it->source=='b'? v(binders[it->index].name):c(chosen.at(it->index));
            for (unsigned j=0;j<it->arity;++j) {
                term=app(term,values.back());
                values.pop_back();
            }
            values.push_back(term);
        }
        return values.back();
    }
};
}

std::optional<string> learn(const Bundle& raw) {
    auto verdict=check(raw.problem,raw.proof);
    if (verdict.status==Status::abort) throw Interrupted(verdict.diagnostic);
    if (verdict.status!=Status::accept || !raw.proof.defs.empty()) return {};
    const auto proof=record::parse_bundle(record::encode(raw));
    auto t=extraction::Expand{}.run(proof.proof.term);
    std::map<string,unsigned> binders, slots;
    Method out;
    while (t->tag==Tag::lam) {
        if (out.binders==32) return {};
        binders[t->name]=out.binders++;
        t=t->right;
    }
    unsigned calls=0;
    auto visit=[&](auto&& self, T u)->bool {
        if (out.steps.size()>=128) return false;
        vector<T> args;
        while (u->tag==Tag::app) {
            args.push_back(u->right);
            u=u->left;
        }
        if (args.size()>32) return false;
        if (u->tag==Tag::var && args.empty() && binders.contains(u->name))
            out.steps.push_back({'b',binders.at(u->name),0});
        else if (u->tag==Tag::con) {
            if (!slots.contains(u->name)) slots.emplace(u->name,slots.size());
            out.steps.push_back({'s',slots.at(u->name),static_cast<unsigned>(args.size())});
            calls+=!args.empty();
        } else return false;
        for (auto it=args.rbegin();it!=args.rend();++it)
            if (!self(self,*it)) return false;
        return true;
    };
    if (!visit(visit,t) || calls<2) return {};
    return out.encode();
}

void validate_method(const string& input) { (void)parse(input); }

std::optional<Bundle> reuse_method(const Problem& q,const string& input,
                                   const std::set<string>& omit) {
    auto method=parse(input);
    Replay replay{q,method,omit,{},{},{},8192,{}};
    auto goal=q.goal;
    for (unsigned i=0;i<method.binders;++i) {
        if (goal->tag!=Tag::pi) return {};
        replay.binders.push_back({goal->name,goal->left});
        goal=goal->right;
    }
    replay.needs.push_back({"",goal});
    replay.run(0);
    return replay.found;
}

}
