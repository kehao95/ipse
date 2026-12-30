#include "judgments.hpp"
#include <algorithm>
#include <limits>
#include <map>

namespace ipse {
namespace {

// Checked syntax is private to a single invocation. Binding indices count
// outwards from zero, constants index the ordered signature (never a caller ID).
using Id = std::size_t;
constexpr Id none = std::numeric_limits<Id>::max();
constexpr Id universe = 0, top = 1;
struct Expr {
    Tag tag;
    Id a = none, b = none;
    Id open = 0; // least number of surrounding binders needed
    Id head = none;
};
struct Typed { Id term, ty; };
struct Entry { std::string name; Id ty, body = none; };

struct Checker {
    Limits limit;
    Id steps = 0;
    std::vector<Expr> nodes;
    std::vector<Entry> globals, context;
    std::map<std::string, Id> index;
    std::string path;

    [[noreturn]] void stop(std::string message, Status s = Status::reject) const {
        throw Result{s, path + ": " + message, steps, nodes.size(), {}, {}};
    }
    void tick(Id depth) {
        if (steps >= limit.steps) stop("step budget", Status::abort);
        if (depth > limit.depth || depth > 512) stop("depth budget", Status::abort);
        ++steps;
    }
    Id make_node(Tag k, Id a = none, Id b = none) {
        if (nodes.size() >= limit.nodes) stop("node budget", Status::abort);
        Id open = 0;
        if (k == Tag::var) open = a + 1;
        if (b != none) {
            open = nodes[b].open;
            if (k != Tag::app && open) --open;
            open = std::max(open, nodes[a].open);
        }
        nodes.push_back({k, a, b, open});
        return nodes.size() - 1;
    }

    // With no replacement, weaken by 'by'. Otherwise discharge slot 'cut'.
    // An argument moved under k binders must first be weakened by k.
    Id subst(Id t, Id cut, Id value, Id by, Id depth) {
        tick(depth);
        const auto e = nodes[t];
        if (e.open <= cut || (value == none && by == 0)) return t;
        if (e.tag == Tag::var) {
            if (value == none) return make_node(Tag::var, e.a + by);
            if (e.a == cut) return subst(value, 0, none, cut, depth+1);
            return make_node(Tag::var, e.a-1);
        }
        const Id a = subst(e.a, cut, value, by, depth+1);
        const Id b = subst(e.b, cut + (e.tag != Tag::app), value, by, depth+1);
        return a == e.a && b == e.b ? t : make_node(e.tag, a, b);
    }

    // Only called on well-typed expressions. Keep the unreduced nodes for
    // auditing even when weak-head reduction later erases an argument.
    Id whnf(Id t, Id depth) {
        tick(depth);
        if (nodes[t].head != none) return nodes[t].head;
        Id u = t;
        for (;;) {
            tick(depth);
            const auto e = nodes[u];
            if (e.head != none) { u = e.head; break; }
            if (e.tag == Tag::con && globals[e.a].body != none) {
                u = globals[e.a].body;
            } else if (e.tag == Tag::app) {
                const Id fn = whnf(e.a, depth+1);
                if (nodes[fn].tag != Tag::lam) {
                    if (fn != e.a) u = make_node(Tag::app, fn, e.b);
                    break;
                }
                u = subst(nodes[fn].b, 0, e.b, 0, depth+1);
            } else break;
        }
        nodes[t].head = u;
        return u;
    }
    bool equal(Id a, Id b, Id depth) {
        tick(depth);
        if (a == b) return true;
        a = whnf(a, depth+1);
        b = whnf(b, depth+1);
        if (a == b) return true;
        const auto x = nodes[a], y = nodes[b];
        if (x.tag != y.tag) return false;
        if (x.b == none) return x.a == y.a;
        return equal(x.a, y.a, depth+1) && equal(x.b, y.b, depth+1);
    }

    std::string show(Id t, int& left) const {
        if (--left < 0) return "...";
        const auto e = nodes[t];
        switch (e.tag) {
        case Tag::kind: return "Kind";
        case Tag::type: return "Type";
        case Tag::var: return "#" + std::to_string(e.a);
        case Tag::con: return globals[e.a].name;
        default: {
            auto a = show(e.a, left);
            auto b = show(e.b, left);
            return (e.tag == Tag::app ? "(" : e.tag == Tag::pi ? "(Pi " : "(lam ")
                   + a + " " + b + ")";
        }}
    }
    std::string show(Id t) const { int left = 48; return show(t, left); }
    [[noreturn]] void mismatch(Id got, Id want) const {
        stop("expected " + show(want) + ", got " + show(got));
    }
    void require(Id got, Id want, Id depth) {
        if (!equal(got, want, depth)) mismatch(got, want);
    }
    void sort(Id ty) const {
        if (!is_sort(ty)) stop("expected a sort, got " + show(ty));
    }
    void name_ok(const std::string& name) const {
        if (!valid_name(name)) stop("invalid name");
    }

    Typed type_rule() const { return {universe, top}; }
    Typed constant(Id i) { return {make_node(Tag::con, i), globals.at(i).ty}; }
    Typed variable(Id position, Id depth) {
        const Id slot = context.size()-1-position;
        const Id ty = subst(context.at(position).ty, 0, none, slot+1, depth);
        return {make_node(Tag::var, slot), ty};
    }
    bool is_sort(Id ty) const { return ty == universe || ty == top; }
    bool is_domain(Typed term, Id depth) { return equal(term.ty, universe, depth); }
    bool binder_body(Tag tag, Typed body) const {
        return tag == Tag::pi ? is_sort(body.ty) : body.ty != top;
    }
    Typed bind(Tag tag, Typed domain, Typed body) {
        const Id ty = tag == Tag::pi ? body.ty : make_node(Tag::pi, domain.term, body.ty);
        return {make_node(tag, domain.term, body.term), ty};
    }
    Expr function_type(Typed fn, Id depth) { return nodes[whnf(fn.ty, depth)]; }
    bool match_argument(const Expr& pi, Typed arg, Id depth) {
        return equal(arg.ty, pi.a, depth);
    }
    Typed apply(Typed fn, const Expr& pi, Typed arg, Id depth) {
        return {make_node(Tag::app, fn.term, arg.term), subst(pi.b, 0, arg.term, 0, depth)};
    }

    Typed infer(T t, Id depth = 0) {
        tick(depth);
        if (!t) stop("missing term", Status::abort);
        auto [k, n, a, b] = *t.node;
        if (!t->shape_ok()) stop("malformed node");
        const Id base = path.size();
        switch (k) {
        case Tag::kind: stop("Kind has no type");
        case Tag::type: return type_rule();
        case Tag::con: {
            name_ok(n);
            auto i = index.find(n);
            if (i == index.end()) stop("unbound constant " + n);
            return constant(i->second);
        }
        case Tag::var: {
            name_ok(n);
            for (Id i = context.size(); i > 0; --i) {
                tick(depth);
                if (context[i-1].name == n) return variable(i-1, depth+1);
            }
            stop("unbound variable " + n);
        }
        case Tag::pi: case Tag::lam: {
            if (!n.empty()) name_ok(n);
            path += ".domain";
            const auto dom = infer(a, depth+1);
            if (!is_domain(dom, depth+1)) mismatch(dom.ty, universe);
            context.push_back({n, dom.term});
            path.resize(base);
            path += ".body";
            const auto body = infer(b, depth+1);
            context.pop_back();
            // By induction all inferred types other than Kind themselves
            // have a sort. Type as a lambda body would require Kind : s.
            if (!binder_body(k, body)) {
                if (k == Tag::pi) sort(body.ty);
                stop("lambda body type Kind has no sort");
            }
            path.resize(base);
            return bind(k, dom, body);
        }
        case Tag::app: {
            path += ".fn";
            const auto fn = infer(a, depth+1);
            const auto fty = function_type(fn, depth+1);
            if (fty.tag != Tag::pi) stop("expected function, got " + show(fn.ty));
            path.resize(base);
            path += ".arg";
            const auto arg = infer(b, depth+1);
            if (!match_argument(fty, arg, depth+1)) mismatch(arg.ty, fty.a);
            path.resize(base);
            return apply(fn, fty, arg, depth+1);
        }}
        stop("invalid tag");
    }
    void declare(const Decl& d, bool extra) {
        path = (extra ? "definition " : "signature ") + d.name;
        name_ok(d.name);
        if (index.contains(d.name)) stop("duplicate declaration");
        if (extra && !d.body) stop("cannot add a primitive to the question");
        if (d.assumption && d.body) stop("a definition cannot be an assumption");
        const Id base = path.size();
        path += ".type";
        const auto ty = infer(d.type);
        sort(ty.ty);
        Id body = none;
        if (d.body) {
            path.resize(base);
            path += ".value";
            const auto value = infer(d.body);
            require(value.ty, ty.term, 0);
            body = value.term;
        }
        index.emplace(d.name, globals.size());
        globals.push_back({d.name, ty.term, body});
    }

    // Walk original syntax including types and erased arguments. All edges
    // point to earlier entries, so a reverse pass gives the transitive closure.
    Result audit(Id goal, Id proof) {
        path = "dependencies";
        std::vector<bool> g(globals.size()), l(context.size());
        auto mark = [&](auto&& visit, Id t, Id n, Id under = 0) -> void {
            tick(under);
            const auto e = nodes[t];
            if (e.tag == Tag::con) g[e.a] = true;
            if (e.tag == Tag::var && e.a >= under) l[n-1-(e.a-under)] = true;
            if (e.b != none) {
                visit(visit, e.a, n, under);
                visit(visit, e.b, n, under + (e.tag != Tag::app));
            }
        };
        mark(mark, goal, l.size());
        mark(mark, proof, l.size());
        for (Id i = l.size(); i-- > 0;)
            if (l[i]) mark(mark, context[i].ty, i);
        for (Id i = g.size(); i-- > 0;) if (g[i]) {
            mark(mark, globals[i].ty, 0);
            if (globals[i].body != none) mark(mark, globals[i].body, 0);
        }
        Result out{Status::accept, {}, steps, nodes.size(), {}, {}};
        for (Id i = 0; i < g.size(); ++i) if (g[i]) out.used.push_back(i);
        for (Id i = 0; i < l.size(); ++i) if (l[i]) out.locals.push_back(i);
        return out;
    }

    explicit Checker(Limits l) : limit(l) {}
    Id prepare(const Problem& q) {
        path = "signature";
        make_node(Tag::type);
        make_node(Tag::kind);
        for (const auto& d : q.signature) declare(d, false);
        for (const auto& x : q.context) {
            path = "context " + x.name;
            name_ok(x.name);
            const auto ty = infer(x.type);
            require(ty.ty, universe, 0);
            context.push_back({x.name, ty.term});
        }
        path = "goal";
        const auto goal = infer(q.goal);
        require(goal.ty, universe, 0);
        return goal.term;
    }

    Result run(const Problem& q, const Proof& p) {
        const Id goal = prepare(q);
        auto locals = std::move(context);
        context.clear();
        for (const auto& d : p.defs) declare(d, true);
        context = std::move(locals);
        path = "proof";
        const auto term = infer(p.term);
        require(term.ty, goal, 0);
        return audit(goal, term.term);
    }
};
} // namespace

Result check(const Problem& q, const Proof& p, Limits limits) {
    try { return Checker(limits).run(q, p); }
    catch (Result& r) { return std::move(r); }
    catch (const std::bad_alloc&) { return {Status::abort, "memory budget", 0, 0, {}, {}}; }
}
// Search state stays outside Checker. Only composition of checked judgments
// enters this adapter, and no scheduler or graph state participates in check().
struct Judgments::State {
    struct LocalScope {
        std::vector<Entry> locals;
        std::optional<Fact> domain;
    };
    struct Checked { Scope scope; Typed value; };
    Checker checker;
    Id goal;
    std::vector<LocalScope> scopes;
    std::vector<Checked> facts;

    State(const Problem& q, Limits limits)
        : checker(limits), goal(checker.prepare(q)),
          scopes{{checker.context, std::nullopt}} {
        checker.path = "local judgment";
    }
    Fact remember(Scope scope, Typed value) {
        facts.push_back({scope, value});
        return {facts.size()-1};
    }
    T export_term(Id t, std::vector<std::string>& names, Id& remaining, Id depth = 0) const {
        if (depth > checker.limit.depth || depth > 512)
            checker.stop("term export depth", Status::abort);
        if (!remaining) checker.stop("term export nodes", Status::abort);
        --remaining;
        const auto x = checker.nodes.at(t);
        switch (x.tag) {
        case Tag::type: return type();
        case Tag::kind: return kind();
        case Tag::var: return v(names.at(names.size()-1-x.a));
        case Tag::con: return c(checker.globals.at(x.a).name);
        default:
            const auto a = export_term(x.a, names, remaining, depth+1);
            if (x.tag == Tag::app) return app(a, export_term(x.b, names, remaining, depth+1));
            auto name = fresh(names);
            names.push_back(name);
            const auto b = export_term(x.b, names, remaining, depth+1);
            names.pop_back();
            return make(x.tag, std::move(name), a, b);
        }
    }
    static std::string fresh(const std::vector<std::string>& names) {
        for (Id i = names.size();; ++i) {
            auto name = "b" + std::to_string(i);
            if (std::find(names.begin(), names.end(), name) == names.end()) return name;
        }
    }
    std::vector<std::string> names(Scope scope) const {
        std::vector<std::string> out;
        for (const auto& entry : scopes.at(scope.id).locals) out.push_back(entry.name);
        return out;
    }
    T export_term(Id term, Scope scope) const {
        auto bindings = names(scope);
        Id remaining = checker.limit.nodes;
        return export_term(term, bindings, remaining);
    }
};
Judgments::Judgments(const Problem& q, Limits limits)
    : state(std::make_unique<State>(q, limits)) {}
Judgments::~Judgments() = default;

Judgments::Fact Judgments::universe(Scope scope) {
    return state->remember(scope, state->checker.type_rule());
}
Judgments::Fact Judgments::constant(Scope scope, Id declaration) {
    return state->remember(scope, state->checker.constant(declaration));
}
Judgments::Fact Judgments::variable(Scope scope, Id position) {
    state->checker.context = state->scopes.at(scope.id).locals;
    return state->remember(scope, state->checker.variable(position, 0));
}
bool Judgments::is_domain(Fact a) {
    return state->checker.is_domain(state->facts.at(a.id).value, 0);
}
std::optional<T> Judgments::argument_type(Fact f) {
    const auto& entry = state->facts.at(f.id);
    const auto pi = state->checker.function_type(entry.value, 0);
    if (pi.tag != Tag::pi) return std::nullopt;
    return state->export_term(pi.a, entry.scope);
}
Judgments::Extension Judgments::extend(Fact a) {
    const auto& entry = state->facts.at(a.id);
    auto& checker = state->checker;
    if (!checker.is_domain(entry.value, 0)) checker.mismatch(entry.value.ty, ipse::universe);
    auto locals = state->scopes.at(entry.scope.id).locals;
    auto name = State::fresh(state->names(entry.scope));
    locals.push_back({name, entry.value.term});
    state->scopes.push_back({std::move(locals), a});
    return {{state->scopes.size()-1}, std::move(name)};
}
std::optional<Judgments::Fact> Judgments::meet(Fact f, Fact u) {
    const auto fn = state->facts.at(f.id);
    const auto arg = state->facts.at(u.id);
    if (fn.scope.id != arg.scope.id) return std::nullopt;
    auto& checker = state->checker;
    const auto pi = checker.function_type(fn.value, 0);
    if (pi.tag != Tag::pi || !checker.match_argument(pi, arg.value, 0)) return std::nullopt;
    return state->remember(fn.scope, checker.apply(fn.value, pi, arg.value, 0));
}
std::optional<Judgments::Fact> Judgments::meet(Tag binder, Fact a, Fact b) {
    const auto domain = state->facts.at(a.id);
    const auto body = state->facts.at(b.id);
    const auto& parent = state->scopes.at(body.scope.id).domain;
    auto& checker = state->checker;
    if ((binder != Tag::pi && binder != Tag::lam) || !parent || parent->id != a.id
        || !checker.binder_body(binder, body.value)) return std::nullopt;
    return state->remember(domain.scope, checker.bind(binder, domain.value, body.value));
}
bool Judgments::answers(Fact f) {
    const auto& entry = state->facts.at(f.id);
    return entry.scope.id == root.id && state->checker.equal(entry.value.ty, state->goal, 0);
}
T Judgments::term(Fact f) const {
    const auto& entry = state->facts.at(f.id);
    return state->export_term(entry.value.term, entry.scope);
}
T Judgments::type_of(Fact f) const {
    const auto& entry = state->facts.at(f.id);
    return state->export_term(entry.value.ty, entry.scope);
}
} // namespace ipse
