#include "live/terms.hpp"

#include <cassert>

using namespace ipse;
using namespace ipse::live;

namespace {

Bundle seed(const Problem& q, Tag tag, const std::string& name) {
    for (auto& b : seeds(q))
        if (b.proof.term->tag == tag && b.proof.term->name == name) return b;
    throw std::runtime_error("missing seed " + name);
}

void ground() {
    const T A = c("A"), B = c("B"), C = c("C");
    const std::vector<Decl> signature{
        {"A", type()}, {"B", type()}, {"C", type()},
        assume("f", arrow(A, B)), assume("g", arrow(B, C))
    };
    Problem producer{signature, {}, C};
    producer.signature.push_back(assume("a", A));
    Problem consumer{signature, {}, C};
    consumer.signature.push_back(assume("b", A));
    validate(producer);
    validate(consumer);
    auto partial = apply(seed(producer, Tag::con, "f"), seed(producer, Tag::con, "a"));
    assert(partial && support(*partial) == "A B a f");
    assert(!transfer(*partial, consumer));
    auto lemma = abstract(*partial);
    assert(lemma && support(*lemma) == "A B f");
    auto shared = transfer(*lemma, consumer);
    assert(shared);
    auto derived = apply(*shared, seed(consumer, Tag::con, "b"));
    assert(derived && support(*derived) == "A B b f");
    auto result = apply(seed(consumer, Tag::con, "g"), *derived);
    assert(result && finish(*result, consumer));

    auto changed = consumer;
    changed.signature[3].assumption = false;
    assert(!transfer(*lemma, changed));
    assert(!abstract(seed(producer, Tag::con, "a")));
    assert(key(consumer, A) == "A");
    assert(key(consumer, arrow(A, A)) == "*");
}

void dependent() {
    const T A = c("A"), P = c("P"), Q = c("Q");
    Problem q{
        {{"A", type()}, {"P", arrow(A, type())}, {"Q", arrow(A, type())},
         {"f", pi({{"x", A}, {"w", P(v("x"))}}, Q(v("x")))},
         {"Pred", arrow(A, type()), lam("z", A, P(v("z")))},
         {"left", A}, {"right", A},
         assume("pl", c("Pred")(c("left"))), assume("pr", P(c("right")))},
        {}, Q(c("left"))
    };
    validate(q);
    auto partial = apply(seed(q, Tag::con, "f"), seed(q, Tag::con, "left"));
    assert(partial && domain(*partial) && key(q, *domain(*partial)) == "P");
    assert(key(q, c("Pred")(c("left"))) == "*");
    assert(!apply(*partial, seed(q, Tag::con, "pr")));
    auto result = apply(*partial, seed(q, Tag::con, "pl"));
    assert(result && finish(*result, q));

    Problem implication = q;
    implication.goal = pi({{"x", A}, {"w", P(v("x"))}}, Q(v("x")));
    const auto scope = opened(implication);
    assert(scope.context.size() == 2);
    partial = apply(seed(implication, Tag::con, "f"),
                    seed(implication, Tag::var, scope.context[0].name));
    assert(partial);
    result = apply(*partial, seed(implication, Tag::var, scope.context[1].name));
    assert(result && finish(*result, implication));
    assert(support(*result) == "#0 #1 A P Q f");

    auto renamed = scope;
    renamed.context = {{"request", A}, {"evidence", P(v("request"))}};
    renamed.goal = Q(v("request"));
    auto moved = transfer(*result, renamed);
    assert(moved && finish(*moved, renamed));
    auto lemma = abstract(*result);
    assert(lemma && lemma->problem.context.empty() && finish(*lemma, implication));

    auto closed = transfer(*result, q);
    assert(closed && closed->problem.context.empty());
    assert(!finish(*closed, q));
}

void rule_meet() {
    const T A = c("A"), B = c("B"), C = c("C"), D = c("D");
    Problem q{
        {{"A", type()}, {"B", type()}, {"C", type()}, {"D", type()},
         assume("f", arrow(A, B)), assume("g", arrow(B, C)),
         assume("h", arrow(C, D)), assume("back", arrow(B, A))},
        {}, D
    };
    auto f = seed(q, Tag::con, "f"), g = seed(q, Tag::con, "g");
    assert(codomain(f) && key(q, *codomain(f)) == "B");
    assert(!compose(f, g));
    auto cycle = compose(seed(q, Tag::con, "back"), f);
    assert(cycle && !finish(*cycle, Problem{q.signature, {}, A}));

    auto fg = compose(g, f);
    assert(fg && support(*fg) == "A B C f g");
    auto chain = compose(seed(q, Tag::con, "h"), *fg);
    assert(chain && !finish(*chain, q));
    auto replay = record::parse_bundle(record::encode(*chain));
    assert(finish(replay, Problem{q.signature, {}, arrow(A, D)}));
    q.signature.push_back(assume("a", A));
    auto moved = transfer(replay, q);
    assert(moved);
    auto result = apply(*moved, seed(q, Tag::con, "a"));
    assert(result && finish(*result, q));
    assert(!codomain(*result) && !compose(f, *result));
    q.signature.erase(q.signature.begin() + 5); // withdraw g
    assert(!transfer(replay, q));
}

void joint_meet() {
    const T A = c("A"), B = c("B"), P = c("P"), J = c("J"), f = c("f");
    Problem q{
        {{"A", type()}, {"B", type()}, {"P", arrow(B, type())},
         {"J", arrow(B, type())}, assume("f", arrow(A, B)),
         assume("join", pi({{"d", B}, {"live0", P(v("d"))}}, J(v("d")))),
         assume("other", B), assume("wrong", P(c("other")))},
        {{"live0", A}, {"ok", P(f(v("live0")))}}, J(f(v("live0")))
    };
    auto joint = seed(q, Tag::con, "join");
    auto inner = seed(q, Tag::con, "f");
    inner.proof.defs.push_back({"LocalF", arrow(A, B), f});
    inner.proof.term = c("LocalF");
    auto rule = compose(joint, inner);
    assert(rule && rule->proof.defs.size() == 1);
    auto bound = apply(*rule, seed(q, Tag::var, "live0"));
    assert(bound && domain(*bound) && key(q, *domain(*bound)) == "P");
    assert(!apply(*bound, seed(q, Tag::con, "wrong")));
    auto result = apply(*bound, seed(q, Tag::var, "ok"));
    assert(result && finish(*result, q));
    assert(support(*result) == "#0 #1 A B J P f join");

    auto shadowed = inner;
    shadowed.problem.context.back().name = "live0";
    assert(!compose(joint, shadowed));
    auto shadowed_joint = joint;
    shadowed_joint.problem.context.back().name = "live0";
    assert(!compose(shadowed_joint, inner));
    inner.problem.context.clear();
    assert(!compose(joint, inner));
    auto rebased = transfer(inner, q);
    assert(rebased && compose(joint, *rebased));
}

void nested_argument() {
    const T X = c("X"), Y = c("Y"), Z = c("Z"), W = c("W");
    Problem q{
        {{"X", type()}, {"Y", type()}, {"Z", type()}, {"W", type()},
         {"Transform", type(), arrow(X, Z)},
         assume("f", arrow(X, Y)), assume("g", arrow(Y, Z)),
         assume("use", arrow(c("Transform"), W))},
        {}, W
    };
    auto use = seed(q, Tag::con, "use");
    assert(!seek_argument(use, 1));
    assert(!seek_argument(use, 8, {"g"}));
    assert(!seek_argument(seed(q, Tag::con, "f"), 8));
    auto nested = seek_argument(use, 8);
    assert(nested && support(*nested) == "Transform X Y Z f g");
    auto answer = apply(use, *nested);
    assert(answer && finish(*answer, q));

    Problem donor = q;
    donor.signature.push_back(assume("a", X));
    auto applied = apply(seed(donor, Tag::con, "f"), seed(donor, Tag::con, "a"));
    assert(applied);
    auto shared = extract(*applied);
    assert(shared && !seek_argument(use, 8, {"f"}));
    nested = seek_argument(use, 8, {"f"}, {*shared});
    assert(nested && support(*nested) == "Transform X Y Z f g");
    answer = apply(use, *nested);
    assert(answer && finish(*answer, q));

    Bundle portable{
        {donor.signature, {}, arrow(X, Y)},
        {{{"Derived", arrow(X, Y), shared->proof.term}}, c("Derived")}
    };
    nested = seek_argument(use, 8, {"f"}, {portable});
    assert(nested && nested->proof.defs.size() == 1);
    answer = apply(use, *nested);
    assert(answer && finish(*answer, q));

    portable.problem.signature[5].assumption = false;
    assert(!seek_argument(use, 8, {"f"}, {portable}));

    q.context.push_back({"local-g", arrow(Y, Z)});
    use = seed(q, Tag::con, "use");
    nested = seek_argument(use, 8, {"g"});
    assert(nested && support(*nested) == "#0 Transform X Y Z f");
    answer = apply(use, *nested);
    assert(answer && finish(*answer, q));
}

void h4_frontier() {
    const T A = c("A"), B = c("B"), C = c("C"), D = c("D");
    Problem q{
        {{"A", type()}, {"B", type()}, {"C", type()}, {"D", type()},
         assume("g", arrow(B, C)), assume("f", arrow(C, D))},
        {{"h", arrow(A, B)}, {"a", A}},
        D
    };
    Bundle root{q, {{}, c("f")(c("g")(v("h")(v("a"))))}};
    auto fallback = abstract(root);
    assert(fallback && support(*fallback) == "A B C D f g");
    auto lemma = extract(root);
    assert(lemma && lemma->problem.context.empty() && lemma->proof.defs.empty());
    assert(support(*lemma) == "B C D f g");
    auto receiving = q;
    receiving.signature.erase(receiving.signature.begin());
    receiving.signature.push_back(assume("b", B));
    receiving.context.clear();
    auto shared = transfer(*lemma, receiving);
    assert(shared);
    auto result = apply(*shared, seed(receiving, Tag::con, "b"));
    assert(result && finish(*result, receiving));
}

void fixed_dependency() {
    const T A = c("A"), P = c("P"), C = c("C");
    Problem q{
        {{"A", type()}, {"P", arrow(A, type())}, {"C", type()},
         assume("a", A), assume("rule", arrow(P(c("a")), C)),
         assume("w", P(c("a")))},
        {}, C
    };
    auto result = apply(seed(q, Tag::con, "rule"), seed(q, Tag::con, "w"));
    assert(result);
    auto lemma = abstract(*result);
    assert(lemma && support(*lemma) == "A C P a rule");

    auto bad = q;
    bad.goal = type();
    bool rejected = false;
    try { validate(bad); }
    catch (const Interrupted&) { throw; }
    catch (const std::runtime_error&) { rejected = true; }
    assert(rejected);
    for (std::size_t i = 0; i <= Limits{}.depth; ++i) q.goal = arrow(A, q.goal);
    bool interrupted = false;
    try { validate(q); }
    catch (const Interrupted&) { interrupted = true; }
    assert(interrupted);
}

void capture_and_alias() {
    const T A = c("A"), R = c("R");
    Problem q{
        {{"A", type()}, {"R", arrow(A, arrow(A, type()))},
         {"Rule", type(), pi({{"z", A}, {"x", A}}, R(v("z"), v("x")))},
         {"f", c("Rule")}},
        {{"x", A}, {"y", A}}, R(v("x"), v("y"))
    };
    validate(q);
    auto f = seed(q, Tag::con, "f");
    assert(domain(f) && key(q, f.problem.goal) == "*");
    auto partial = apply(f, seed(q, Tag::var, "x"));
    assert(partial);
    auto result = apply(*partial, seed(q, Tag::var, "y"));
    assert(result && finish(*result, q));

    q.goal = c("Rule");
    const auto scope = opened(q);
    assert(scope.context.size() == 4);
    partial = apply(seed(q, Tag::con, "f"), seed(q, Tag::var, scope.context[2].name));
    assert(partial);
    result = apply(*partial, seed(q, Tag::var, scope.context[3].name));
    assert(result && finish(*result, q));
}

} // namespace

int main() {
    ground();
    dependent();
    fixed_dependency();
    h4_frontier();
    rule_meet();
    joint_meet();
    nested_argument();
    capture_and_alias();
}
