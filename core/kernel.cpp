#include "kernel.hpp"
#include <algorithm>
#include <limits>
#include <map>

namespace horos {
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

class Checker {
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
    void require(Id got, Id want, Id depth) {
        if (!equal(got, want, depth)) stop("expected " + show(want) + ", got " + show(got));
    }
    void sort(Id ty) const {
        if (ty != universe && ty != top) stop("expected a sort, got " + show(ty));
    }
    void name_ok(const std::string& name) const {
        if (!valid_name(name)) stop("invalid name");
    }

    Typed infer(T t, Id depth = 0) {
        tick(depth);
        if (!t) stop("missing term", Status::abort);
        auto [k, n, a, b] = *t.node;
        if (!t->shape_ok()) stop("malformed node");
        const Id base = path.size();
        switch (k) {
        case Tag::kind: stop("Kind has no type");
        case Tag::type: return {universe, top};
        case Tag::con: {
            name_ok(n);
            auto i = index.find(n);
            if (i == index.end()) stop("unbound constant " + n);
            return {make_node(k, i->second), globals[i->second].ty};
        }
        case Tag::var: {
            name_ok(n);
            for (Id i = context.size(); i > 0; --i) {
                tick(depth);
                if (context[i-1].name == n) {
                    const Id slot = context.size()-i;
                    Id ty = subst(context[i-1].ty, 0, none, slot+1, depth+1);
                    return {make_node(k, slot), ty};
                }
            }
            stop("unbound variable " + n);
        }
        case Tag::pi: case Tag::lam: {
            if (!n.empty()) name_ok(n);
            path += ".domain";
            const auto dom = infer(a, depth+1);
            require(dom.ty, universe, depth+1);
            context.push_back({n, dom.term});
            path.resize(base);
            path += ".body";
            const auto body = infer(b, depth+1);
            context.pop_back();
            if (k == Tag::pi) sort(body.ty);
            // By induction all inferred types other than Kind themselves
            // have a sort. Type as a lambda body would require Kind : s.
            else if (body.ty == top) stop("lambda body type Kind has no sort");
            path.resize(base);
            const Id ty = k == Tag::pi ? body.ty : make_node(Tag::pi, dom.term, body.ty);
            return {make_node(k, dom.term, body.term), ty};
        }
        case Tag::app: {
            path += ".fn";
            const auto fn = infer(a, depth+1);
            const auto fty = nodes[whnf(fn.ty, depth+1)];
            if (fty.tag != Tag::pi) stop("expected function, got " + show(fn.ty));
            path.resize(base);
            path += ".arg";
            const auto arg = infer(b, depth+1);
            require(arg.ty, fty.a, depth+1);
            path.resize(base);
            return {make_node(k, fn.term, arg.term), subst(fty.b, 0, arg.term, 0, depth+1)};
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

public:
    explicit Checker(Limits l) : limit(l) {}
    Result run(const Problem& q, const Proof& p) {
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

        auto locals = std::move(context);
        context.clear();
        for (const auto& d : p.defs) declare(d, true);
        context = std::move(locals);
        path = "proof";
        const auto term = infer(p.term);
        require(term.ty, goal.term, 0);
        return audit(goal.term, term.term);
    }
};
} // namespace

Result check(const Problem& q, const Proof& p, Limits limits) {
    try { return Checker(limits).run(q, p); }
    catch (Result& r) { return std::move(r); }
    catch (const std::bad_alloc&) { return {Status::abort, "memory budget", 0, 0, {}, {}}; }
}
} // namespace horos
