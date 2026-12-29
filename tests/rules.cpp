#include "kernel.hpp"

#include <cstdlib>
#include <iostream>
#include <string_view>

namespace {

using namespace horos;

[[noreturn]] void fail(std::string_view label, const Result& result) {
    std::cerr << label << ": status " << static_cast<int>(result.status)
              << ", " << result.diagnostic << '\n';
    std::exit(EXIT_FAILURE);
}

Result expect(std::string_view label, const Problem& q, const Proof& p, Status status,
              Limits limits = {}) {
    auto result = check(q, p, limits);
    if (result.status != status) fail(label, result);
    return result;
}

void calculation_boundaries() {
    const auto D = c("D"), C = c("C"), a = c("a"), b = c("b");
    const auto P = c("P"), f = c("f"), K = c("K");
    Problem q{{{"D", type()}, {"C", type()}, {"a", D}, {"b", D}, {"foreign", C}}, {}, D};

    const auto polymorphic = lam("A", type(), lam("x", v("A"), v("x")));
    expect("universe argument is rejected before beta reduction", q, {{}, polymorphic(D, a)},
           Status::reject);
    expect("the reduced expression by itself is valid", q, {{}, a}, Status::accept);
    expect("an unused argument must still have the domain type", q,
           {{}, lam("x", D, a)(c("foreign"))}, Status::reject);

    q.signature.push_back({"f", arrow(D, D)});
    q.signature.push_back({"P", arrow(arrow(D, D), type())});
    q.context = {{"h", P(f)}};
    q.goal = P(lam("x", D, f(v("x"))));
    expect("conversion does not use eta", q, {{}, v("h")}, Status::reject);

    q.signature.push_back({"K", arrow(D, type()), lam("x", D, C)});
    q.context = {{"u", K(a)}};
    q.goal = K(b);
    expect("delta and beta erase a valid index", q, {{}, v("u")}, Status::accept);
    q.goal = K(c("foreign"));
    expect("goal cannot be normalized to hide an invalid index", q, {{}, v("u")}, Status::reject);
    q.goal = type();
    expect("goal must have sort Type", q, {{}, C}, Status::reject);
    q.goal = D;
    expect("an abstracted universe has no result sort", q,
           {{{"family", arrow(D, type()), lam("x", D, type())}}, a}, Status::reject);
    q.signature.push_back({"illicit", kind()});
    expect("Kind cannot serve as a declaration type", q, {{}, a}, Status::reject);
}

void scopes_and_dependent_application() {
    const auto D = c("D"), C = c("C"), F = c("F"), f = c("f");
    const auto annotation = pi("x", D, pi("y", D, F(v("x"))));
    Problem q{{{"D", type()}, {"C", type()}, {"F", arrow(D, type())}, {"f", annotation}},
              {{"y", D}}, pi("renamed", D, F(v("y")))};
    expect("dependent application substitutes under a remaining binder", q,
           {{}, f(v("y"))}, Status::accept);
    q.goal = pi("renamed", D, F(v("renamed")));
    expect("dependent application cannot capture the actual argument", q,
           {{}, f(v("y"))}, Status::reject);

    q.goal = arrow(F(v("y")), F(v("y")));
    expect("a binder annotation uses the enclosing scope", q,
           {{}, lam("y", F(v("y")), v("y"))}, Status::accept);
    q.goal = arrow(D, arrow(C, C));
    expect("a body uses the nearest binding", q, {{}, lam("x", D, lam("x", C, v("x")))},
           Status::accept);
    q.goal = arrow(D, arrow(C, D));
    expect("the nearest binding has its own type", q, {{}, lam("x", D, lam("x", C, v("x")))},
           Status::reject);
    q.goal = D;
    expect("a local name cannot be used as a constant", q, {{}, c("y")}, Status::reject);
    q.context = {{"w", F(v("later"))}, {"later", D}};
    expect("a dependent local declaration has no forward reference", q, {{}, v("later")},
           Status::reject);

    // The type annotation of the inner lambda is under a binder too.
    const auto predicate = c("Predicate");
    const auto z = v("z");
    q.signature.push_back({"Predicate", pi("z", D, arrow(arrow(F(z), D), type()))});
    const auto indexed = lam("z", D, predicate(z, lam("r", F(z), z)));
    q.context = {{"outer", D}, {"h", indexed(v("outer"))}};
    q.goal = predicate(v("outer"), lam("outer", F(v("outer")), v("outer")));
    expect("reusing a name does not turn an argument into a captured witness", q,
           {{}, v("h")}, Status::reject);
    q.goal = predicate(v("outer"), lam("inner", F(v("outer")), v("outer")));
    expect("beta substitution acts on annotations as well as bodies", q,
           {{}, v("h")}, Status::accept);
}

void generated_capture_cases() {
    const auto D = c("D"), P = c("P");
    for (int depth = 1; depth <= 8; ++depth) {
        auto function_type = D;
        auto source = v("x");
        auto expected = v("outer");
        auto captured = v("renamed0");
        for (int i = 0; i < depth; ++i) {
            const auto suffix = std::to_string(i);
            const auto source_name = i == 0 ? "outer" : "binder" + suffix;
            const auto target_name = "renamed" + suffix;
            function_type = arrow(D, function_type);
            source = lam(source_name, D, source);
            expected = lam(target_name, D, expected);
            captured = lam(target_name, D, captured);
        }
        const auto redex = lam("x", D, source)(v("outer"));
        Problem q{{{"D", type()}, {"P", arrow(function_type, type())}},
                  {{"outer", D}, {"h", P(redex)}}, P(expected)};
        expect("generated beta reduction preserves the outer reference", q, {{}, v("h")},
               Status::accept);
        q.goal = P(captured);
        expect("generated beta reduction does not select an inner reference", q, {{}, v("h")},
               Status::reject);
    }
}

void declarations_and_limits() {
    const auto D = c("D"), a = c("a"), f = c("f"), Fn = c("Fn");
    Problem q{{{"D", type()}, {"a", D}, {"Fn", type(), arrow(D, D)}, {"f", Fn}}, {}, D};
    const Proof valid{{}, f(a)};
    expect("delta can expose a function type", q, valid, Status::accept);
    expect("zero steps abort a valid proof", q, valid, Status::abort, Limits{.steps = 0});
    expect("node limit aborts a valid proof", q, valid, Status::abort, Limits{.nodes = 1});
    expect("depth limit aborts a valid proof", q, valid, Status::abort, Limits{.depth = 0});
    const Proof invalid{{}, f(c("missing"))};
    expect("sufficient budget reveals an unbound argument", q, invalid, Status::reject);
    expect("insufficient budget cannot report rejection", q, invalid, Status::abort,
           Limits{.steps = 0});
    expect("missing proof material aborts", q, {}, Status::abort);

    expect("proof cannot add an axiom", q, {{assume("new", D)}, c("new")}, Status::reject);
    expect("proof cannot shadow a signature declaration", q, {{{"a", D, f(a)}}, a},
           Status::reject);
    expect("even an unused proof definition must type-check", q,
           {{{"unused", D, lam("x", D, v("x"))}}, a}, Status::reject);
    expect("a candidate definition cannot refer to itself", q, {{{"loop", D, c("loop")}}, a},
           Status::reject);
    expect("cyclic definitions fail in their declared order", q,
           {{{"first", D, c("second")}, {"second", D, c("first")}}, a}, Status::reject);
    expect("an acyclic forward reference still fails", q,
           {{{"first", D, c("second")}, {"second", D, a}}, a}, Status::reject);
    expect("ordered closed definitions are valid", q,
           {{{"second", D, a}, {"first", D, c("second")}}, c("first")}, Status::accept);
    q.context = {{"local", D}};
    expect("signature definitions cannot capture the original context", q,
           {{{"escapes", D, v("local")}}, a}, Status::reject);
    q.signature.push_back({"bad", D, c("later")});
    q.signature.push_back({"later", D, a});
    expect("the original signature is checked sequentially even for unused entries", q,
           {{}, a}, Status::reject);
}

void bounded_conversion() {
    const auto D = c("D"), a = c("a");
    Problem q{{{"D", type()}, {"a", D}, {"Fn0", type(), arrow(D, D)}}, {}, D};
    for (int i = 1; i <= 48; ++i) {
        q.signature.push_back({"Fn" + std::to_string(i), type(), c("Fn" + std::to_string(i - 1))});
    }
    q.signature.push_back({"f", c("Fn48")});
    const auto baseline = expect("the same signature checks without unfolding the alias chain", q,
                                 {{}, a}, Status::accept);
    const Proof proof{{}, c("f")(a)};
    expect("full conversion follows the finite alias chain", q, proof, Status::accept);
    expect("a restricted conversion budget yields abort", q, proof, Status::abort,
           Limits{.steps = baseline.steps + 8});
}

void actual_dependencies() {
    const auto D = c("D"), U = c("U");
    const Problem q{
        {{"D", type()}, {"U", arrow(D, type()), lam("d", D, D)},
         {"unusedBase", D}, {"Goal", type(), D}, assume("seed", D),
         {"seedAlias", D, c("seed")}, {"dead", D, c("unusedBase")}},
        {{"index", D}, {"witness", U(v("index"))}, {"unusedLocal", U(c("unusedBase"))}},
        c("Goal")};
    const Proof p{
        {{"relay", arrow(D, D), lam("x", D, lam("unused", D, v("x"))(c("seedAlias")))},
         {"unusedProof", D, c("dead")}, {"last", arrow(D, D), c("relay")}},
        c("last")(v("witness"))};

    const auto result = expect("audited proof type-checks", q, p, Status::accept);
    if (result.used != std::vector<std::size_t>{0, 1, 3, 4, 5, 7, 9} ||
        result.locals != std::vector<std::size_t>{0, 1}) {
        fail("dependency closure includes the goal, declaration types, and original bodies", result);
    }
}

} // namespace

int main() {
    calculation_boundaries();
    scopes_and_dependent_application();
    generated_capture_cases();
    declarations_and_limits();
    bounded_conversion();
    actual_dependencies();
    std::cout << "Horos core rule tests passed\n";
}
