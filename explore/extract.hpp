#pragma once

// Untrusted H4 candidate search shared by the CLI and live search.
#include "record.hpp"

#include <algorithm>
#include <map>
#include <optional>
#include <set>

namespace ipse::extraction {
using record::Bundle;
using record::Missing;
using record::encode;
using namespace std;
using Env = map<string,T>;
using Names = set<string>;

struct Cost {
    size_t calls=0, steps=0, rejected=0;
    Result charge(Result r) {
        ++calls;
        steps += r.steps;
        if (r.status == Status::abort) throw Missing(r.diagnostic);
        if (r.status == Status::reject) ++rejected;
        return r;
    }
};

inline void require(bool ok, const string& msg) { if (!ok) throw runtime_error(msg); }

// A second, separate question checks definitional equality of proof terms.
// Close the two proofs over the same context and compare Seal(old) and
// Seal(new) by conversion at an opaque, fresh family. Neither Seal nor the
// test premise appears in the original question or in an exported module.
inline bool same_proof(Cost& cost, const Problem& q, T old, T updated, const vector<Decl>& defs) {
    Problem test{q.signature, {}, {}};
    test.signature.insert(test.signature.end(), defs.begin(), defs.end());
    string seal;
    size_t serial = 0;
    do {
        seal = "Seal" + to_string(serial++);
    } while (any_of(test.signature.begin(), test.signature.end(),
                    [&](const Decl& d) { return d.name == seal; }));
    auto ty = q.goal;
    for (auto i=q.context.rbegin(); i!=q.context.rend(); ++i) {
        ty = pi(i->name, i->type, ty);
        old = lam(i->name, i->type, old);
        updated = lam(i->name, i->type, updated);
    }
    test.signature.push_back({seal, arrow(ty, type())});
    test.context.push_back({"h", c(seal)(old)});
    test.goal = c(seal)(updated);
    return cost.charge(check(test, {{}, v("h")})).status == Status::accept;
}

// Input binder names are canonical wire slots. Fresh names are disjoint
// from them. Only the certificate's own definitions are unfolded.
struct Expand {
    Env defs;
    size_t fresh=0, fuel=2'000'000;
    T run(T t, const Env& vars={}, size_t depth=0) {
        if (depth>256 || !fuel--) throw Missing("expansion budget");
        if (t->tag==Tag::var && vars.contains(t->name)) return vars.at(t->name);
        if (t->tag==Tag::con && defs.contains(t->name))
            return run(defs.at(t->name), {}, depth+1);
        if (!t->right) return t;
        auto a = run(t->left, vars, depth+1);
        if (t->tag==Tag::app) {
            auto b = run(t->right, vars, depth+1);
            if (a->tag==Tag::lam) return run(a->right, {{a->name,b}}, depth+1);
            return app(a,b);
        }
        auto name = "x"+to_string(fresh++);
        Env next = vars;
        next[t->name] = v(name);
        return make(t->tag, name, a, run(t->right, next, depth+1));
    }
};

inline bool same(T a, T b) {
    if (a.node==b.node) return true;
    return a && b && a->tag==b->tag && a->name==b->name &&
           same(a->left,b->left) && same(a->right,b->right);
}
inline T head(T t) { while (t->tag==Tag::app) t=t->left; return t; }
inline T replace_one(T t, T original, T by) {
    if (t.node==original.node) return by;
    if (!t->right) return t;
    return make(t->tag,t->name,replace_one(t->left,original,by),replace_one(t->right,original,by));
}

// Structural matching against an independently supplied complete proof.
// It finds existing instances. It does not guess an absent proof.
struct Match {
    Env parameters, bound;
    bool run(T pattern, T actual) {
        if (pattern->tag==Tag::var) {
            auto& n=pattern->name;
            if (parameters.contains(n)) {
                auto& slot=parameters.at(n);
                if (!slot) slot=actual;
                return same(slot,actual);
            }
            return bound.contains(n) && same(bound.at(n),actual);
        }
        if (pattern->tag!=actual->tag) return false;
        if (!pattern->right) return pattern->name==actual->name;
        if (!run(pattern->left,actual->left)) return false;
        if (pattern->tag!=Tag::app) bound[pattern->name]=v(actual->name);
        const bool ok=run(pattern->right,actual->right);
        bound.erase(pattern->name);
        return ok;
    }
};

struct Site { T term; Env scope; };
inline vector<Site> sites(const Bundle& b) {
    require(b.proof.defs.empty(),"flatten proof definitions first");
    vector<Site> found;
    Env scope;
    for (const auto& x : b.problem.context) scope.emplace(x.name,x.type);
    auto visit = [&](auto&& self, T t) -> void {
        if (t->tag==Tag::lam) {
            scope.emplace(t->name,t->left);
            self(self,t->right);
            scope.erase(t->name);
        } else if (t->tag==Tag::app) {
            auto h = head(t);
            require(h->tag!=Tag::lam,"flatten beta redexes first");
            if (h->tag==Tag::con) found.push_back({t,scope});
            vector<T> args;
            for (;t->tag==Tag::app;t=t->left) args.push_back(t->right);
            for (auto i=args.rbegin();i!=args.rend();++i) self(self,*i);
        }
    };
    visit(visit,b.proof.term);
    return found;
}

// A support is the set of primitive object types named, transitively, by
// a declaration. Proposals use only the source signature.
struct Library {
    map<string,Decl> decl;
    map<string,Names> support;
    explicit Library(const Problem& q) {
        for (const auto& d : q.signature) {
            decl.emplace(d.name,d);
            Names deps;
            auto collect = [&](auto&& self, T t) -> void {
                if (!t) return;
                if (t->tag==Tag::con) {
                    const auto& s = support.at(t->name);
                    deps.insert(s.begin(),s.end());
                }
                self(self,t->left); self(self,t->right);
            };
            collect(collect,d.type); collect(collect,d.body);
            if (!d.body && d.type->tag==Tag::type) deps.insert(d.name);
            support.emplace(d.name,std::move(deps));
        }
    }
};

struct Outside {};
struct Hole { string name; T type, original; };
struct Cut {
    const Library& lib;
    const Site& site;
    bool restrict_types, abstract_atoms;
    vector<Hole> holes;
    Expand expansion;
    Cut(const Library& l, const Site& s, bool r, bool a)
        : lib(l),site(s),restrict_types(r),abstract_atoms(a) {}

    // Only propose types for explicit, saturated applications. No
    // conversion decisions here. The independent kernel checks the proposal.
    T result(T t) {
        vector<T> args;
        for (;t->tag==Tag::app;t=t->left) args.push_back(t->right);
        if (t->tag!=Tag::con && !site.scope.contains(t->name)) throw Outside{};
        T ty = t->tag==Tag::con ? lib.decl.at(t->name).type : site.scope.at(t->name);
        Env vars;
        for (auto i=args.rbegin();i!=args.rend();++i) {
            if (ty->tag!=Tag::pi) throw Outside{};
            vars[ty->name] = *i;
            ty=ty->right;
        }
        if (ty->tag==Tag::pi || ty->tag==Tag::type) throw Outside{};
        return expansion.run(ty,vars);
    }
    bool external(T h) const {
        if (h->tag==Tag::var) return site.scope.contains(h->name);
        if (h->tag!=Tag::con) return false;
        auto ty = lib.decl.at(h->name).type;
        if (abstract_atoms && ty->tag!=Tag::pi && ty->tag!=Tag::type) return true;
        if (!restrict_types) return false;
        const auto& root = lib.support.at(head(site.term)->name);
        const auto& used = lib.support.at(h->name);
        return !includes(root.begin(),root.end(),used.begin(),used.end());
    }
    T project(T t) {
        auto h = head(t);
        if (external(h)) {
            for (auto& x : holes) if (same(x.original,t)) return v(x.name);
            // An obligation can itself refer to objects on the frontier.
            // Close its type first, so that all references point backwards.
            if (holes.size()>=64) throw Outside{};
            auto ty = project(result(t));
            auto name = "p"+to_string(holes.size());
            holes.push_back({name,ty,t});
            return v(name);
        }
        if (!t->right) return t;
        auto a=project(t->left);
        auto b=project(t->right);
        return make(t->tag,t->name,a,b);
    }
    // Count rule occurrences in the retained proof, never references in
    // a parameter's type or in a binder annotation.
    size_t count_rules(T t) const {
        if (t->tag==Tag::con) return lib.decl.at(t->name).assumption;
        if (t->tag==Tag::lam) return count_rules(t->right);
        if (t->tag==Tag::app) return count_rules(t->left)+count_rules(t->right);
        return 0;
    }
};

struct Candidate {
    size_t rules;
    Decl lemma;
    T original;
    vector<T> args;
    set<string> sources;
};

inline T apply_args(const string& id, const vector<T>& args) {
    T t=c(id);
    for (auto a:args) t=t(a);
    return t;
}
inline string def_line(const Decl& d) {
    auto s=encode(Problem{},Proof{{d},c(d.name)});
    return s.substr(s.find("def "),s.find("\nterm ")-s.find("def "));
}

struct Discovery {
    vector<Candidate> candidates;
    size_t tried=0, outside=0, trivial=0;
};

inline Discovery propose(const Bundle& b, const Library& lib, const vector<Site>& all,
                          Cost& cost) {
    const auto& q = b.problem;
    Discovery result;
    auto& candidates = result.candidates;
    map<string,size_t> seen;
    for (const auto& site : all) {
        const auto& top = lib.decl.at(head(site.term)->name);
        if (!top.assumption) continue;
        for (bool minimal : {true,false}) for (bool atoms : {true,false}) {
            ++result.tried;
            try {
                Cut cut(lib,site,minimal,atoms);
                auto ty=cut.result(site.term);
                auto body=cut.project(site.term);
                auto retained = cut.count_rules(body);
                ty=cut.project(ty);
                if (retained<2 || cut.holes.empty() ||
                    any_of(cut.holes.begin(),cut.holes.end(),[&](auto& x){return same(x.type,ty);})) {
                    ++result.trivial;
                    continue;
                }
                vector<T> args;
                for (auto& x:cut.holes) args.push_back(x.original);
                for (auto i=cut.holes.rbegin();i!=cut.holes.rend();++i) {
                    body=lam(i->name,i->type,body);
                    ty=pi(i->name,i->type,ty);
                }
                Decl d{"Candidate",ty,body};
                // Reject escaping inner binders and ill-typed abstractions.
                auto r=cost.charge(check({q.signature,{},ty},{{},body}));
                if (r.status!=Status::accept) continue;
                auto [it,inserted]=seen.emplace(def_line(d),candidates.size());
                if (inserted) candidates.push_back({retained,d,site.term,std::move(args),{}});
                const string base=minimal ? "root" : "full";
                candidates[it->second].sources.insert(base+(atoms ? "+atoms" : ""));
            } catch (const Outside&) { ++result.outside; }
        }
    }
    // Score by retained rule occurrences, then by fewer arguments. Break
    // remaining ties in source order, independently of spelling or address.
    stable_sort(candidates.begin(),candidates.end(),[](auto& a,auto& b) {
        if (a.rules!=b.rules) return a.rules>b.rules;
        return a.args.size()<b.args.size();
    });
    return result;
}

inline std::optional<Bundle> reconstruct(const Bundle& source, const Candidate& item,
                                          Cost& cost, Result& verdict) {
    const auto replacement = apply_args(item.lemma.name, item.args);
    auto term = replace_one(source.proof.term, item.original, replacement);
    Bundle rebuilt{source.problem, {{item.lemma}, term}};
    verdict = cost.charge(check(rebuilt.problem, rebuilt.proof));
    if (verdict.status != Status::accept ||
        !same_proof(cost, rebuilt.problem, source.proof.term, term, rebuilt.proof.defs))
        return std::nullopt;
    return rebuilt;
}

} // namespace ipse::extraction
