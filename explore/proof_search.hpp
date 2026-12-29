#pragma once

// Bounded untrusted proof search for the standalone explorer and live tasks.
#include "kernel.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <queue>
#include <set>
#include <tuple>
#include <utility>

namespace ipse::proof_search {

struct Rule { T term, ty; unsigned height = 0, nodes = 1; std::size_t order = 0; };
using Scope = std::vector<Rule>;
struct Limit {};
struct Frame {
    unsigned& count;
    explicit Frame(unsigned& n) : count(n) { if (++count > 512) throw Limit{}; }
    ~Frame() { --count; }
};

struct Search {
    std::size_t bound, steps = 0, fresh = 0;
    unsigned active = 0;
    bool clipped = false;

    void step() {
        if (steps >= bound) throw Limit{};
        ++steps;
    }

    // Every application has strictly more tree nodes than either input.
    // In the ground fragment, without clipping, the first *popped* witness
    // is therefore minimal for its atom. Charge repeated uses separately,
    // just as the independent record and verifier must. Cycles cannot seed.
    static bool horn(T t) {
        while (t->tag == Tag::pi && t->left->tag == Tag::con) t = t->right;
        return t->tag == Tag::con;
    }

    T ground(Scope initial, T target) {
        std::vector<Binding> prefix;
        while (target->tag == Tag::pi) {
            step();
            const auto name = "hyp" + std::to_string(prefix.size());
            initial.push_back({v(name), target->left});
            prefix.push_back({name, target->left});
            target = target->right;
        }
        auto later = [](const Rule& a, const Rule& b) {
            return std::tie(a.nodes,a.order) > std::tie(b.nodes,b.order);
        };
        std::size_t serial = 0;
        for (auto& r : initial) r.order = serial++;
        std::priority_queue<Rule,Scope,decltype(later)> queue(later,std::move(initial));
        std::map<std::string,Rule> facts;
        std::map<std::string,Scope> waiting;
        auto fire = [&](const Rule& r, const Rule& x) {
            const auto height = 1 + std::max(r.height, x.height);
            const auto nodes = 1 + r.nodes + x.nodes;
            if (height + prefix.size() > Limits{}.depth ||
                nodes + 2*prefix.size() > Limits{}.nodes) { clipped = true; return; }
            queue.push({r.term(x.term), r.ty->right, height, nodes, serial++});
        };
        while (!queue.empty()) {
            step();
            const Rule r = queue.top();
            queue.pop();
            if (r.ty->tag == Tag::pi) {
                const auto& key = r.ty->left->name;
                auto it = facts.find(key);
                if (it != facts.end()) fire(r, it->second);
                else waiting[key].push_back(r);
                continue;
            }
            const auto& key = r.ty->name;
            if (key == target->name) {
                T proof = r.term;
                for (auto p = prefix.rbegin(); p != prefix.rend(); ++p)
                    proof = lam(p->name, p->type, proof);
                return proof;
            }
            if (!facts.emplace(key, r).second) continue;
            auto wait = waiting.find(key);
            if (wait != waiting.end()) {
                for (const auto& dep : wait->second) fire(dep, r);
                waiting.erase(wait);
            }
        }
        return {};
    }

    using Slots = std::map<std::string,T>;
    using Yield = std::function<bool(T)>;

    // Rename *all* binders inside the term when opening a rule. An outer
    // local may have the same original slot number as an inner binder.
    std::string name() { return "s" + std::to_string(fresh++); }
    T replace(T t, Slots& slots) {
        Frame frame(active);
        step();
        if (t->tag == Tag::var) {
            const auto it = slots.find(t->name);
            return it == slots.end() ? t : it->second;
        }
        if (!t->right) return t;
        auto a = replace(t->left,slots);
        if (t->tag == Tag::app) return a(replace(t->right,slots));
        const auto key = name();
        // An unfilled outer argument still owns a slot. Restore it even
        // when the corresponding term hasn't been found yet.
        const auto [i, added] = slots.try_emplace(t->name);
        const auto old = std::exchange(i->second, v(key));
        auto b = replace(t->right,slots);
        if (added) slots.erase(i);
        else i->second = old;
        return make(t->tag, key, a, b);
    }

    // First-order matching. Only the rule's quantified parameters are
    // assignable. In particular a local assumption is never a wildcard.
    bool match(T pat, T goal, Slots& slots) {
        Frame frame(active);
        step();
        if (pat->tag == Tag::var) {
            if (auto i = slots.find(pat->name); i != slots.end()) {
                if (!i->second) { i->second = goal; return true; }
                Slots fixed;
                return match(i->second, goal, fixed);
            }
        }
        if (pat->tag != goal->tag) return false;
        if (pat->tag == Tag::pi || pat->tag == Tag::lam) {
            if (!match(pat->left,goal->left,slots)) return false;
            T x = v(name());
            Slots a{{pat->name,x}}, b{{goal->name,x}};
            auto left = replace(pat->right,a);
            auto right = replace(goal->right,b);
            return match(left,right,slots);
        }
        if (pat->name != goal->name) return false;
        return !pat->right || (match(pat->left, goal->left, slots)
                             && match(pat->right, goal->right, slots));
    }

    // Earlier argument choices are scoped to this application. A failed
    // later premise resumes the earlier generator at its next witness.
    bool fill(const Scope& env, Rule r, Slots& slots, unsigned depth, const Yield& emit) {
        Frame frame(active);
        if (r.ty->tag != Tag::pi) return emit(r.term);
        auto& x = slots.at(r.ty->name);
        auto next = [&] { return fill(env, {r.term(x), r.ty->right}, slots, depth, emit); };
        if (x) return next();
        T need = replace(r.ty->left,slots);
        return seek(env, need, depth, [&](T argument) {
            x = argument;
            const bool done = next();
            x = {};
            return done;
        });
    }

    // Preserving a function as an object matters to later premises.
    // The kernel does not silently equate f with (λx. f x).
    bool direct(const Scope& env, T goal, const Yield& emit) {
        for (const auto& r : env) {
            Slots fixed;
            if (match(r.ty,goal,fixed) && emit(r.term)) return true;
        }
        return false;
    }

    bool seek(const Scope& env, T goal, unsigned depth, const Yield& emit) {
        Frame frame(active);
        step();
        if (!depth) { clipped = true; return false; }
        if (goal->tag == Tag::pi) {
            if (direct(env,goal,emit)) return true;
            auto key = name();
            Scope inner = env;
            inner.push_back({v(key),goal->left});
            Slots subst{{goal->name,v(key)}};
            auto body = replace(goal->right,subst);
            return seek(inner,body,depth-1,[&](T t){ return emit(lam(key,goal->left,t)); });
        }
        for (const auto& rule : env) {
            Slots slots;
            auto result = rule.ty;
            while (result->tag == Tag::pi) {
                slots.emplace(result->name,T{});
                result = result->right;
            }
            if (match(result,goal,slots) && fill(env,rule,slots,depth-1,emit)) return true;
        }
        return false;
    }

    static Scope generators(const Problem& q, const std::set<std::string>& exclude = {}) {
        Scope env;
        for (const auto& d : q.signature) {
            if (exclude.contains(d.name)) continue;
            auto tail = d.type;
            while (tail->tag == Tag::pi) tail = tail->right;
            if (tail->tag != Tag::type) env.push_back({c(d.name), d.type});
        }
        for (const auto& b : q.context) env.push_back({v(b.name), b.type});
        return env;
    }

    T run(const Problem& q) {
        auto env = generators(q);
        T proof;
        auto found = [&](T t){ proof = t; return true; };
        // An unrelated dependent rule must not disable cheap saturation.
        if (horn(q.goal)) {
            if (q.goal->tag == Tag::pi && direct(env,q.goal,found)) return proof;
            Scope simple;
            for (const auto& r : env) if (horn(r.ty)) simple.push_back(r);
            const bool entire = simple.size() == env.size();
            proof = ground(std::move(simple),q.goal);
            if (proof || entire) return proof;
        }
        for (unsigned depth = 1; depth <= 128; depth *= 2) {
            clipped = false;
            if (seek(env,q.goal,depth,found)) return proof;
            if (!clipped) break;
        }
        return {};
    }
};

} // namespace ipse::proof_search
