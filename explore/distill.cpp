#include "distill.hpp"
#include "extract.hpp"

namespace ipse::distillation {
namespace {
using namespace extraction;
using namespace std;

Bundle flatten(const Bundle& source, Cost& cost, string& key) {
    const auto verdict = cost.charge(check(source.problem, source.proof));
    require(verdict.status == Status::accept, "invalid source: " + verdict.diagnostic);
    // Canonical local slots cannot collide with the expander's fresh binders.
    auto b = record::parse_bundle(encode(source));
    Expand expansion;
    for (const auto& d : b.proof.defs) expansion.defs.emplace(d.name, d.body);
    auto t = expansion.run(b.proof.term);
    require(same_proof(cost, b.problem, b.proof.term, t, b.proof.defs),
            "expansion changed a source proof");
    b.proof = {{}, t};
    const auto trace=cost.charge(check(b.problem, b.proof));
    require(trace.status==Status::accept,"source did not close after expansion");
    Problem support{{},{},b.problem.goal};
    for (auto i:trace.used) support.signature.push_back(b.problem.signature.at(i));
    for (auto i:trace.locals) support.context.push_back(b.problem.context.at(i));
    key=encode(Bundle{support,b.proof});
    // Beta substitution can share pointers between two occurrences.
    // Give each occurrence a stable, separate position for replacement.
    return record::parse_bundle(encode(b));
}

// First-order anti-unification on saturated applications. A disagreement
// is keyed by the entire ordered pair. Two occurrences equal only on one
// side need two distinct parameters. Generalize the parameter types first.
struct Compare {
    Cut left, right;
    struct Pair { T a, b; Binding slot; };
    vector<Pair> holes;
    size_t fuel = 200000;

    Compare(const Library& l, const Site& x, const Library& r, const Site& y)
        : left(l,x,false,false), right(r,y,false,false) {}

    T common(T x, T y, size_t depth = 0) {
        if (depth > Limits{}.depth || !fuel--) throw Outside{};
        auto a = head(x), b = head(y);
        if (a->tag == Tag::con && b->tag == Tag::con && a->name == b->name) {
            vector<pair<T,T>> args;
            auto u=x, w=y;
            while (u->tag==Tag::app && w->tag==Tag::app) {
                args.emplace_back(u->right,w->right);
                u=u->left;
                w=w->left;
            }
            if (u->tag==Tag::con && w->tag==Tag::con) {
                T out = a;
                for (auto i=args.rbegin(); i!=args.rend(); ++i)
                    out=app(out,common(i->first,i->second,depth+1));
                return out;
            }
        }
        if ((a->tag!=Tag::con && a->tag!=Tag::var) ||
            (b->tag!=Tag::con && b->tag!=Tag::var)) throw Outside{};
        for (const auto& h : holes)
            if (same(h.a,x) && same(h.b,y)) return v(h.slot.name);
        auto ty=common(left.result(x),right.result(y),depth+1);
        if (holes.size()>=64) throw Outside{};
        auto name="p"+to_string(holes.size());
        holes.push_back({x,y,{name,ty}});
        return v(name);
    }

    Decl schema() {
        auto x=left.site.term, y=right.site.term;
        auto body=common(x,y);
        if (left.count_rules(body)<2) throw Outside{};
        auto ty=common(left.result(x),right.result(y));
        if (holes.empty()) throw Outside{};
        for (const auto& h : holes)
            if (same(h.slot.type,ty)) throw Outside{};
        for (auto i=holes.rbegin(); i!=holes.rend(); ++i) {
            ty=pi(i->slot.name,i->slot.type,ty);
            body=lam(i->slot.name,i->slot.type,body);
        }
        return {"Common",ty,body};
    }
};

// Strip unused declarations in their original order. Identity includes
// every dependency body and its classification, not just the target type.
optional<Bundle> close_rule(const Problem& q, const Decl& d, Cost& cost) {
    Bundle rule{{q.signature,{},d.type},{{},d.body}};
    const auto r=cost.charge(check(rule.problem, rule.proof));
    if (r.status!=Status::accept) return nullopt;
    rule.problem.signature.clear();
    for (auto i:r.used) rule.problem.signature.push_back(q.signature.at(i));
    if (cost.charge(check(rule.problem, rule.proof)).status!=Status::accept) return nullopt;
    return rule;
}

struct Source {
    size_t index;
    Bundle flat;
    Library library;
    vector<Site> all;
    Source(size_t i, Bundle b)
        : index(i), flat(std::move(b)), library(flat.problem), all(sites(flat)) {}
};

// Run the same check on every source, including the one which suggested
// the lemma. Never infer provenance from the equality of two conclusions.
optional<Instance> instance(const Source& s, const Bundle& rule, Cost& cost,
                            optional<size_t> at = nullopt) {
    auto pattern=rule.proof.term;
    vector<string> slots;
    while (pattern->tag==Tag::lam) {
        slots.push_back(pattern->name);
        pattern=pattern->right;
    }
    string id="Common";
    for (size_t n=0; s.library.decl.contains(id); ++n) id="Common"+to_string(n);
    Decl d{id,rule.problem.goal,rule.proof.term};
    auto local=close_rule(s.flat.problem,d,cost);
    if (!local || encode(*local)!=encode(rule)) return nullopt;
    if (at && *at>=s.all.size()) return nullopt;
    const auto end=at?*at+1:s.all.size();
    for (size_t i=at.value_or(0);i<end;++i) {
        const auto& site=s.all[i];
        Match match;
        for (const auto& slot:slots) match.parameters[slot]={};
        if (!match.run(pattern,site.term)) continue;
        vector<T> args;
        for (const auto& slot:slots)
            if (match.parameters.at(slot)) args.push_back(match.parameters.at(slot));
        if (args.size()!=slots.size()) continue;
        Candidate candidate{0,d,site.term,std::move(args),{}};
        Result verdict{};
        auto rebuilt=reconstruct(s.flat,candidate,cost,verdict);
        if (rebuilt && binary_search(verdict.used.begin(),verdict.used.end(),
                                     s.flat.problem.signature.size())) return Instance{s.index,i,std::move(*rebuilt)};
    }
    return nullopt;
}
} // namespace

std::vector<Law> discover(const std::vector<record::Bundle>& inputs) {
    using namespace extraction;
    Cost cost;
    std::vector<Source> sources;
    std::set<std::string> distinct;
    std::set<std::string> rules;
    for (size_t i=0;i<inputs.size();++i) {
        std::string key;
        auto flat=flatten(inputs[i],cost,key);
        if (distinct.insert(key).second)
            sources.emplace_back(i,std::move(flat));
    }
    if (sources.size()<2) return {};
    for (size_t i=0;i<sources.size();++i) {
        const auto& s=sources[i];
        auto remember=[&](const Decl& decl) {
            if (auto rule=close_rule(s.flat.problem,decl,cost))
                rules.insert(encode(*rule));
        };
        // Include the same single-proof abstractions used by the live explorer.
        for (const auto& candidate:propose(s.flat,s.library,s.all,cost).candidates)
            remember(candidate.lemma);
        for (size_t j=0;j<i;++j) {
            const auto& other=sources[j];
            for (const auto& x:s.all) for (const auto& y:other.all) {
                if (head(x.term)->name!=head(y.term)->name) continue;
                try {
                    remember(Compare{s.library,x,other.library,y}.schema());
                } catch (const Outside&) {
                    // No abstraction in this fragment at this pair of sites.
                }
            }
        }
    }
    std::vector<Law> out;
    // Use exactly the binders that later replay will see. Check the record
    // limits while discovery can still report an interruption, before a
    // worker hands the discoveries to the commit transaction.
    for (const auto& encoded:rules) {
        Law law{record::parse_bundle(encoded),{}};
        for (const auto& s:sources)
            if (auto rebuilt=instance(s,law.rule,cost))
                law.instances.push_back(std::move(*rebuilt));
        if (law.instances.size()<2) continue;
        for (const auto& item:law.instances) (void)encode(item.rebuilt);
        out.push_back(std::move(law));
    }
    return out;
}

std::string audit(const record::Bundle& law, const record::Bundle& original,
                  std::size_t site, const record::Bundle& rebuilt) {
    using namespace extraction;
    Cost cost;
    std::string key;
    Source src(0,flatten(original,cost,key));
    auto expected=instance(src,law,cost,site);
    require(expected && encode(expected->rebuilt)==encode(rebuilt),
            "changed source, lemma, application site or reconstruction");
    return key;
}
} // namespace ipse::distillation
