#include "terms.hpp"
#include "explore/extract.hpp"
#include "explore/proof_search.hpp"

#include <algorithm>
#include <map>
#include <set>

namespace ipse::live {
namespace {

using Subst = std::map<std::string, T>;
using Names = std::vector<std::string>;

Result verify(const Bundle& b) {
    auto r = check(b.problem, b.proof);
    if (r.status == Status::abort) throw Interrupted(r.diagnostic);
    return r;
}

std::optional<Bundle> approved(Bundle b) {
    if (verify(b).status == Status::accept) return b;
    return std::nullopt;
}

class Rewrite {
    std::set<std::string> reserved;
    std::size_t serial = 0, steps = 0;

public:
    explicit Rewrite(const Problem& q) {
        for (const auto& b : q.context) reserved.insert(b.name);
    }
    std::string fresh() {
        for (;;) {
            auto name = "live" + std::to_string(serial++);
            if (reserved.insert(name).second) return name;
        }
    }
    void tick(std::size_t depth) {
        if (++steps > Limits{}.steps || depth > Limits{}.depth)
            throw Interrupted("term rewrite budget");
    }

    // Input free locals belong to the source context. Output free locals
    // belong to the destination context or were allocated with fresh().
    T term(T t, Subst& locals, const Subst& globals, std::size_t depth = 0) {
        tick(depth);
        if (t->tag == Tag::var || t->tag == Tag::con) {
            const auto& slots = t->tag == Tag::var ? locals : globals;
            auto it = slots.find(t->name);
            return it == slots.end() ? t : it->second;
        }
        if (!t->right) return t;
        auto a = term(t->left, locals, globals, depth + 1);
        if (t->tag == Tag::app) return app(a, term(t->right, locals, globals, depth + 1));
        auto name = fresh();
        auto [slot, added] = locals.try_emplace(t->name);
        auto old = std::exchange(slot->second, v(name));
        auto b = term(t->right, locals, globals, depth + 1);
        if (added) locals.erase(slot);
        else slot->second = old;
        return make(t->tag, name, a, b);
    }
    T term(T t, Subst locals = {}) {
        return term(t, locals, {});
    }
    T head(T t, const Bundle& env, std::size_t depth = 0) {
        for (;;) {
            tick(depth);
            if (!t) throw Interrupted("missing term");
            if (t->tag == Tag::con) {
                const auto find = [&](const Decl& d) { return d.name == t->name; };
                const auto& base = env.problem.signature;
                const auto& defs = env.proof.defs;
                auto d = std::find_if(base.begin(), base.end(), find);
                if (d != base.end()) {
                    if (!d->body) return t;
                    t = d->body;
                    continue;
                }
                auto extra = std::find_if(defs.begin(), defs.end(), find);
                if (extra == defs.end() || !extra->body) return t;
                t = extra->body;
            } else if (t->tag == Tag::app) {
                auto f = head(t->left, env, depth + 1);
                if (f->tag != Tag::lam) return app(f, t->right);
                t = term(f->right, {{f->name, t->right}});
            } else return t;
        }
    }
};

std::size_t slot(const Names& scope, const std::string& name) {
    auto i = std::find(scope.rbegin(), scope.rend(), name);
    return static_cast<std::size_t>(i - scope.rbegin());
}

// The names of binders are presentation details. Free references in two
// context prefixes match only when they denote the same position.
bool same(T a, T b, Names& left, Names& right) {
    if (!a || !b) return !a && !b;
    if (a->tag != b->tag) return false;
    if (a->tag == Tag::var) return slot(left, a->name) == slot(right, b->name);
    if (!a->right) return a->name == b->name;
    if (!same(a->left, b->left, left, right)) return false;
    if (a->tag == Tag::app) return same(a->right, b->right, left, right);
    left.push_back(a->name);
    right.push_back(b->name);
    auto equal = same(a->right, b->right, left, right);
    left.pop_back();
    right.pop_back();
    return equal;
}

bool same(const Decl& a, const Decl& b) {
    Names left, right;
    return a.name == b.name && a.assumption == b.assumption &&
           same(a.type, b.type, left, right) && same(a.body, b.body, left, right);
}

bool merge_definitions(std::vector<Decl>& defs, const std::vector<Decl>& added) {
    const auto prior = [&](const Decl& d) {
        return std::find_if(defs.begin(), defs.end(),
                            [&](const Decl& old) { return old.name == d.name; });
    };
    for (const auto& d : added) {
        auto old = prior(d);
        if (old != defs.end() && !same(*old, d)) return false;
    }
    for (const auto& d : added)
        if (prior(d) == defs.end()) defs.push_back(d);
    return true;
}

Subst context_slots(const Problem& src, const Problem& dst, const Result& trace) {
    Names left, right;
    auto n = std::min(src.context.size(), dst.context.size());
    for (std::size_t i = 0; i < n; ++i) {
        const auto& a = src.context[i];
        const auto& b = dst.context[i];
        if (!same(a.type, b.type, left, right)) break;
        left.push_back(a.name);
        right.push_back(b.name);
    }
    Subst locals;
    for (auto i : trace.locals) {
        if (i >= left.size() ||
            std::find_if(dst.context.begin() + i + 1, dst.context.end(),
                         [&](const Binding& b) { return b.name == dst.context[i].name; }) != dst.context.end())
            return {};
        locals.emplace(left[i], v(right[i]));
    }
    return locals;
}

bool authorized(const Bundle& b, const Problem& dst, const Result& trace) {
    const auto& base = b.problem.signature;
    for (auto i : trace.used) {
        if (i >= base.size()) continue;
        auto d = std::find_if(dst.signature.begin(), dst.signature.end(),
                              [&](const Decl& x) { return x.name == base[i].name; });
        if (d == dst.signature.end() || !same(base[i], *d)) return false;
    }
    return true;
}

void constants(T t, std::set<std::string>& names) {
    if (!t) return;
    if (t->tag == Tag::con) names.insert(t->name);
    if (!t->right) return;
    constants(t->left, names);
    constants(t->right, names);
}

Bundle close(const Bundle& src, const Result& trace, bool generalize,
             std::vector<T>* arguments = nullptr) {
    Problem derived;
    Proof proof;
    const auto& base = src.problem.signature;
    Rewrite rewrite(src.problem);
    Subst globals, locals;
    std::vector<Binding> parameters;
    std::set<std::string> fixed;
    for (auto i : trace.used) {
        const auto& d = i < base.size() ? base[i] : src.proof.defs[i - base.size()];
        constants(d.type, fixed);
        constants(d.body, fixed);
    }
    for (auto i : trace.used) {
        const auto& d = i < base.size() ? base[i] : src.proof.defs[i - base.size()];
        // A constant on which a retained declaration depends cannot change
        // meaning inside the proof. Ground givens used directly can become
        // parameters, as can arbitrary object-level local bindings.
        const auto shape = generalize && d.assumption && !fixed.contains(d.name)
                               ? rewrite.head(d.type, src)->tag : Tag::pi;
        if (shape != Tag::pi && shape != Tag::type) {
            const auto name = rewrite.fresh();
            parameters.push_back({name, rewrite.term(d.type, locals, globals)});
            globals.emplace(d.name, v(name));
            if (arguments) arguments->push_back(c(d.name));
        } else (i < base.size() ? derived.signature : proof.defs).push_back(d);
    }
    for (std::size_t i = 0; i < src.problem.context.size(); ++i) {
        const auto& b = src.problem.context[i];
        if (!std::binary_search(trace.locals.begin(), trace.locals.end(), i)) continue;
        auto name = rewrite.fresh();
        parameters.push_back({name, rewrite.term(b.type, locals, globals)});
        locals[b.name] = v(name);
        if (arguments) arguments->push_back(v(b.name));
    }
    derived.goal = rewrite.term(src.problem.goal, locals, globals);
    proof.term = rewrite.term(src.proof.term, locals, globals);
    for (auto i = parameters.rbegin(); i != parameters.rend(); ++i) {
        derived.goal = pi(i->name, i->type, derived.goal);
        proof.term = lam(i->name, i->type, proof.term);
    }
    return {std::move(derived), std::move(proof)};
}

} // namespace

void validate(const Problem& q) {
    const Bundle identity{
        {q.signature, q.context, arrow(q.goal, q.goal)},
        {{}, lam("live-validate", q.goal, v("live-validate"))}
    };
    auto result = verify(identity);
    if (result.status != Status::accept)
        throw std::runtime_error("invalid question: " + result.diagnostic);
}

Problem opened(const Problem& q) {
    Problem scope = q;
    Rewrite rewrite(scope);
    const Bundle env{q, {}};
    auto goal = rewrite.head(scope.goal, env);
    if (goal->tag != Tag::pi) return scope;
    goal = rewrite.term(goal);
    for (;;) {
        scope.context.push_back({goal->name, goal->left});
        // Do not unfold under the binder until it has become a local.
        goal = rewrite.head(goal->right, env);
        if (goal->tag != Tag::pi) break;
        goal = rewrite.term(goal);
    }
    scope.goal = goal;
    return scope;
}

std::vector<Bundle> seeds(const Problem& q) {
    const auto scope = opened(q);
    std::vector<Bundle> result;
    auto add = [&](T ty, T value) {
        auto b = approved({{scope.signature, scope.context, ty}, {{}, value}});
        if (b) result.push_back(std::move(*b));
    };
    for (const auto& d : scope.signature) add(d.type, c(d.name));
    // A shadowed binding cannot be referred to by name here.
    std::map<std::string, std::size_t> visible;
    for (std::size_t i = 0; i < scope.context.size(); ++i)
        visible[scope.context[i].name] = i;
    for (std::size_t i = 0; i < scope.context.size(); ++i) {
        const auto& b = scope.context[i];
        if (visible.at(b.name) == i) add(b.type, v(b.name));
    }
    return result;
}

std::optional<T> domain(const Bundle& f) {
    Rewrite rewrite(f.problem);
    auto ft = rewrite.head(f.problem.goal, f);
    if (ft->tag == Tag::pi) return ft->left;
    return std::nullopt;
}

std::optional<T> codomain(const Bundle& f) {
    Rewrite rewrite(f.problem);
    auto ft = rewrite.head(f.problem.goal, f);
    if (ft->tag == Tag::pi) return ft->right;
    return std::nullopt;
}

bool function_type(const Bundle& b, T ty) {
    Rewrite rewrite(b.problem);
    return rewrite.head(ty,b)->tag==Tag::pi;
}

std::optional<Bundle> seek_goal(const Problem& target, unsigned depth,
                                const std::set<std::string>& exclude,
                                const std::vector<Bundle>& additional) try {
    if (depth == 0 || depth > 128) throw std::invalid_argument("invalid search depth");
    auto scope = record::parse_question(record::encode(target));
    Rewrite rewrite(scope);
    auto goal = rewrite.head(scope.goal, {scope, {}});

    proof_search::Search search{16'384};
    auto env = search.generators(scope, exclude);
    std::vector<Decl> definitions;
    for (const auto& item : additional) {
        auto input = transfer(item, scope);
        if (!input || !merge_definitions(definitions, input->proof.defs)) continue;
        auto ty = rewrite.head(input->problem.goal, *input);
        env.push_back({input->proof.term, ty});
    }
    T witness;
    auto found = [&](T t) {
        witness = t;
        return true;
    };
    if (!search.seek(env, goal, depth, found)) return std::nullopt;
    auto moved = transfer({scope, {std::move(definitions), witness}}, target);
    if (!moved) return std::nullopt;
    moved->problem = target;
    return approved(std::move(*moved));
} catch (const proof_search::Limit&) {
    return std::nullopt;
} catch (const record::Missing& error) {
    throw Interrupted(error.what());
}

std::optional<Bundle> seek_argument(const Bundle& f, unsigned depth,
                                    const std::set<std::string>& exclude,
                                    const std::vector<Bundle>& additional) {
    if (verify(f).status != Status::accept) return std::nullopt;
    auto need = domain(f);
    if (!need || !function_type(f,*need)) return std::nullopt;
    return seek_goal({f.problem.signature,f.problem.context,*need},depth,exclude,additional);
}

namespace {

bool same_context(const Problem& a, const Problem& b) {
    if (a.context.size() != b.context.size()) return false;
    Names left, right;
    for (std::size_t i = 0; i < a.context.size(); ++i) {
        const auto& x = a.context[i];
        const auto& y = b.context[i];
        // No implicit closure of a shadowed slot when composing rules.
        if (std::find(left.begin(), left.end(), x.name) != left.end() ||
            std::find(right.begin(), right.end(), y.name) != right.end() ||
            !same(x.type, y.type, left, right)) return false;
        left.push_back(x.name);
        right.push_back(y.name);
    }
    return true;
}

// A dependent result type can mention the argument itself. The question
// is checked before proof-local definitions are in scope, so inline those
// definitions in its type while retaining the proof's original support.
T in_question(Rewrite& rewrite, T value, const std::vector<Decl>& defs) {
    if (defs.empty()) return value;
    Subst locals, bodies;
    for (const auto& d : defs)
        bodies.emplace(d.name, rewrite.term(d.body, locals, bodies));
    return rewrite.term(value, locals, bodies);
}

enum class Plug { value, rule };

std::optional<Bundle> plug(const Bundle& f, const Bundle& x, Plug mode) {
    if (verify(f).status != Status::accept) return std::nullopt;
    const auto& a = f.problem.signature;
    const auto& b = x.problem.signature;
    if (a.size() != b.size() || !std::equal(a.begin(), a.end(), b.begin(),
        [](const Decl& left, const Decl& right) { return same(left, right); })) return std::nullopt;
    auto moved = transfer(x, f.problem);
    if (!moved || (mode == Plug::rule && !same_context(f.problem, x.problem)))
        return std::nullopt;
    Rewrite rewrite(f.problem);
    auto ft = rewrite.head(f.problem.goal, f);
    if (ft->tag != Tag::pi) return std::nullopt;
    Bundle out = f;
    if (!merge_definitions(out.proof.defs, moved->proof.defs)) return std::nullopt;

    auto arg = moved->proof.term;
    std::optional<Binding> missing;
    if (mode == Plug::rule) {
        auto input = domain(*moved);
        if (!input) return std::nullopt;
        missing = Binding{rewrite.fresh(), *input};
        arg = app(arg, v(missing->name));
    }
    auto index = in_question(rewrite, arg, moved->proof.defs);
    out.problem.goal = rewrite.term(ft->right, {{ft->name, index}});
    out.proof.term = app(f.proof.term, arg);
    if (missing) {
        out.problem.goal = pi(missing->name, missing->type, out.problem.goal);
        out.proof.term = lam(missing->name, missing->type, out.proof.term);
    }
    return approved(std::move(out));
}

} // namespace

std::optional<Bundle> apply(const Bundle& f, const Bundle& x) {
    return plug(f, x, Plug::value);
}

std::optional<Bundle> compose(const Bundle& outer, const Bundle& inner) {
    return plug(outer, inner, Plug::rule);
}

std::optional<Problem> prerequisite(const Bundle& rule, Problem target) {
    if (!same_context(rule.problem,target)) return std::nullopt;
    auto moved=transfer(rule,target);
    if (!moved) return std::nullopt;
    Rewrite rewrite(target);
    auto remaining=rewrite.head(moved->problem.goal,*moved);
    auto term=moved->proof.term;
    const auto wanted=key(target,target.goal);
    std::vector<Binding> telescope;
    while (remaining->tag==Tag::pi) {
        if (telescope.size()>=Limits{}.depth) throw Interrupted("rule binding depth");
        const auto slot=rewrite.fresh();
        telescope.push_back({slot,remaining->left});
        term=app(term,v(slot));
        remaining=rewrite.head(rewrite.term(remaining->right,{{remaining->name,v(slot)}}),*moved);
        const auto result=key(target,remaining);
        if (wanted!="*" && result!="*" && wanted!=result) continue;

        // Check the exact requested result under this prefix of the rule's
        // binders. The prefix is only a potential route. Actual inputs are
        // substituted one at a time by apply(), then checked again.
        Bundle continuation{target,{moved->proof.defs,term}};
        for (auto i=telescope.rbegin();i!=telescope.rend();++i) {
            continuation.problem.goal=pi(i->name,i->type,continuation.problem.goal);
            continuation.proof.term=lam(i->name,i->type,continuation.proof.term);
        }
        if (verify(continuation).status!=Status::accept) continue;
        target.goal=telescope.front().type;
        return target;
    }
    return std::nullopt;
}

std::optional<Bundle> transfer(const Bundle& src, const Problem& dst) {
    auto trace = verify(src);
    if (trace.status != Status::accept || !authorized(src, dst, trace)) return std::nullopt;
    auto slots = context_slots(src.problem, dst, trace);
    if (slots.size() != trace.locals.size()) {
        auto closed = close(src, trace, false);
        return transfer(closed, dst);
    }
    Bundle out{dst, {}};
    const auto base = src.problem.signature.size();
    for (auto i : trace.used)
        if (i >= base) out.proof.defs.push_back(src.proof.defs[i - base]);
    Rewrite rewrite(dst);
    out.problem.goal = rewrite.term(src.problem.goal, slots);
    out.proof.term = rewrite.term(src.proof.term, slots);
    return approved(std::move(out));
}

std::optional<Bundle> conditional(const Bundle& src, const Problem& dst) {
    const auto trace = verify(src);
    if (trace.status != Status::accept || authorized(src, dst, trace) ||
        src.proof.term->tag==Tag::con || src.proof.term->tag==Tag::var) return {};
    // Close over private locals first. A signature cannot depend on them.
    auto body = close(src,trace,false);
    if (!body.proof.defs.empty()) return {};
    Rewrite rewrite(dst);
    Subst global, local;
    std::vector<Binding> inputs;
    std::vector<Decl> keep;
    for (const auto& d : body.problem.signature) {
        if (std::any_of(dst.signature.begin(), dst.signature.end(),
                        [&](const auto& q){ return same(d,q); })) {
            // Never specialize a retained declaration to a different dependency.
            std::set<std::string> used;
            constants(d.type,used);
            constants(d.body,used);
            for (const auto& name : used) if (global.contains(name)) return {};
            keep.push_back(d);
        } else {
            if (!d.assumption || d.body) return {};
            auto name = rewrite.fresh();
            inputs.push_back({name,rewrite.term(d.type,local,global)});
            global.emplace(d.name,v(name));
        }
    }
    if (inputs.empty()) return {};
    body.problem.signature = std::move(keep);
    body.problem.goal = rewrite.term(body.problem.goal,local,global);
    body.proof.term = rewrite.term(body.proof.term,local,global);
    for (auto i=inputs.rbegin();i!=inputs.rend();++i) {
        body.problem.goal = pi(i->name,i->type,body.problem.goal);
        body.proof.term = lam(i->name,i->type,body.proof.term);
    }
    return transfer(body,dst);
}

std::optional<Bundle> abstract(const Bundle& src) try {
    auto trace = verify(src);
    if (trace.status != Status::accept) return std::nullopt;
    if (src.proof.term->tag == Tag::var || src.proof.term->tag == Tag::con)
        return std::nullopt;
    std::vector<T> arguments;
    auto candidate = close(src, trace, true, &arguments);
    if (arguments.empty()) return std::nullopt;
    auto lemma = approved(std::move(candidate));
    if (!lemma) return std::nullopt;

    auto reapplied = lemma->proof.term;
    for (auto arg : arguments) reapplied = app(reapplied, arg);
    if (verify({src.problem, {src.proof.defs, reapplied}}).status != Status::accept)
        return std::nullopt;
    extraction::Cost cost;
    if (!extraction::same_proof(cost, src.problem, src.proof.term, reapplied, src.proof.defs))
        return std::nullopt;
    return lemma;
} catch (const record::Missing& error) {
    throw Interrupted(error.what());
}

std::optional<Bundle> extract(const Bundle& src) try {
    if (verify(src).status != Status::accept) return std::nullopt;
    if (src.proof.term->tag != Tag::app) return abstract(src);

    // The H4 expander and parameter names use prefixes disjoint from the
    // wire-format binders. Canonicalize in memory before running H4.
    auto flat = record::parse_bundle(record::encode(src));
    extraction::Expand expansion;
    for (const auto& d : flat.proof.defs) expansion.defs.emplace(d.name, d.body);
    auto unfolded = expansion.run(flat.proof.term);
    extraction::Cost cost;
    if (!extraction::same_proof(cost, flat.problem, flat.proof.term, unfolded, flat.proof.defs))
        return abstract(src);
    flat.proof = {{}, unfolded};
    if (verify(flat).status != Status::accept) return abstract(src);

    const auto head = extraction::head(unfolded);
    if (unfolded->tag == Tag::app && head->tag == Tag::con) {
        const extraction::Library library(flat.problem);
        extraction::Site site{unfolded, {}};
        for (const auto& b : flat.problem.context) site.scope.emplace(b.name, b.type);
        const auto proposed = extraction::propose(flat, library, {site}, cost);
        std::string name;
        std::size_t serial = 0;
        do { name = "H4_live" + std::to_string(serial++); } while (library.decl.contains(name));
        for (auto candidate : proposed.candidates) {
            candidate.lemma.name = name;
            Result verdict{};
            if (extraction::reconstruct(flat, candidate, cost, verdict))
                return Bundle{{flat.problem.signature, {}, candidate.lemma.type},
                              {{}, candidate.lemma.body}};
        }
    }
    return abstract(src);
} catch (const record::Missing& error) {
    throw Interrupted(error.what());
}

std::optional<Bundle> finish(const Bundle& item, const Problem& q) {
    if (auto direct = transfer(item, q)) {
        direct->problem = q;
        if (auto done = approved(std::move(*direct))) return done;
    }
    const auto scope = opened(q);
    if (scope.context.size() == q.context.size()) return std::nullopt;
    auto out = transfer(item, scope);
    if (!out) return std::nullopt;
    for (std::size_t i = scope.context.size(); i-- > q.context.size();) {
        const auto& b = scope.context[i];
        out->proof.term = lam(b.name, b.type, out->proof.term);
    }
    out->problem = q;
    return approved(std::move(*out));
}

std::string key(const T&) { return "*"; }

std::string key(const Problem& env, const T& type) {
    auto head = type;
    while (head && head->tag == Tag::app) head = head->left;
    if (!head || head->tag != Tag::con) return "*";
    auto d = std::find_if(env.signature.begin(), env.signature.end(),
                          [&](const Decl& x) { return x.name == head->name; });
    return d != env.signature.end() && !d->body ? d->name : "*";
}

std::string support(const Bundle& b) {
    const auto r = verify(b);
    if (r.status != Status::accept)
        throw std::runtime_error("invalid construction: " + r.diagnostic);
    std::set<std::string> names;
    for (auto i : r.used)
        if (i < b.problem.signature.size()) names.insert(b.problem.signature[i].name);
    for (auto i : r.locals) names.insert("#" + std::to_string(i));
    std::string result;
    for (const auto& name : names) {
        if (!result.empty()) result += ' ';
        result += name;
    }
    return result;
}

}
