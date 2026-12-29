#include "examples.hpp"

namespace horos {
namespace {

void shared_examples(std::vector<Example>& examples) {
    const auto D = c("Design"), A = c("MeetsA"), B = c("MeetsB"), goal = c("Target");
    const auto d = v("d"), d0 = c("d0"), d1 = c("d1");
    const auto combine = v("combine"), a0 = v("a0"), b0 = v("b0"), b1 = v("b1");
    const Problem problem{
        {{"Design", type()}, {"MeetsA", pi("d", D, type())},
         {"MeetsB", pi("d", D, type())}, {"Target", type()}, {"d0", D}, {"d1", D}},
        {{"combine", pi("d", D, arrow(A(d), arrow(B(d), goal)))},
         {"a0", A(d0)}, {"b0", B(d0)}, {"b1", B(d1)}},
        goal
    };
    const auto conditional = lam("b", B(d0), combine(d0, a0, v("b")));
    examples.push_back({"shared-design", problem, {{}, combine(d0, a0, b0)}});
    examples.push_back({"shared-mixed-design", problem, {{}, combine(d0, a0, b1)}, Status::reject});
    examples.push_back({"shared-open-obligation", problem, {{}, conditional}, Status::reject});
    auto conditional_problem = problem;
    conditional_problem.goal = arrow(B(d0), goal);
    examples.push_back({"shared-conditional", conditional_problem, {{}, conditional}});
    examples.push_back({"shared-added-axiom", problem,
        {{assume("newEvidence", B(d0))}, combine(d0, a0, c("newEvidence"))}, Status::reject});
}

// Each equality step below records its endpoints alongside its LF proof term.
// The helper only composes the given equations using symmetry, transitivity,
// and congruence. The kernel checks every law application.
struct MatrixStep {
    T from, to, proof;

    MatrixStep then(const MatrixStep& next) const {
        return {from, next.to, c("matrixEqTrans")(from, to, next.to, proof, next.proof)};
    }

    MatrixStep reversed() const {
        return {to, from, c("matrixEqSym")(from, to, proof)};
    }
};

template<class Expression>
MatrixStep in_context(const MatrixStep& step, Expression expression) {
    const auto binder = v("rewrittenMatrix");
    return {expression(step.from), expression(step.to),
            c("matrixEqCong")(step.from, step.to, step.proof,
                             lam("rewrittenMatrix", c("Matrix"), expression(binder)))};
}

// For M' = v vᵀ − u uᵀ, show M(T) − M(0) + ∫u uᵀ ⪰ 0.
// We only need continuity of M' and u. No integration of v is required.
void continuous_examples(std::vector<Example>& examples) {
    const auto mat = c("Matrix"), vec = c("Vector"), dur = c("Duration");
    const auto time = c("Time"), start = c("start"), end = c("end");
    const auto eq = c("matrixEq"), psd = c("matrixPSD");
    const auto add = c("matrixAdd"), sub = c("matrixSub"), outer = c("outer");
    const auto cont = c("continuousMatrix"), vector_cont = c("continuousVector");
    const auto c1 = c("continuouslyDifferentiable"), integral = c("integral");
    const auto a = v("a"), b = v("b"), d = v("d"), x = v("x");
    const auto length = v("T"), t = v("t"), m = v("M"), mdot = v("Mdot");
    const auto f = v("f"), g = v("g"), u = v("u"), w = v("v");
    const auto matrix_curve = arrow(time(length), mat);
    const auto vector_curve = arrow(time(length), vec);
    const auto density = lam("t", time(length), outer(u(t), u(t)));
    const auto change = sub(m(end(length)), m(start(length)));
    const auto goal = psd(add(change, integral(length, density)));

    // Duration models nonnegative real lengths. Time(T) models [0,T].
    // Matrix and Vector use one fixed finite dimension throughout.
    Problem problem{{
        {"Matrix", type()}, {"Vector", type()}, {"Duration", type()},
        {"Time", pi("T", dur, type())},
        {"start", pi("T", dur, time(length))}, {"end", pi("T", dur, time(length))},
        {"matrixEq", pi({{"a", mat}, {"b", mat}}, type())},
        {"matrixPSD", pi("a", mat, type())},
        {"matrixAdd", arrow(mat, arrow(mat, mat))}, {"matrixSub", arrow(mat, arrow(mat, mat))},
        {"outer", arrow(vec, arrow(vec, mat))},
        assume("matrixEqSym", pi({{"a", mat}, {"b", mat}},
            arrow(eq(a, b), eq(b, a)))),
        assume("matrixEqTrans", pi({{"a", mat}, {"b", mat}, {"d", mat}},
            arrow(eq(a, b), arrow(eq(b, d), eq(a, d))))),
        assume("matrixEqCong", pi({{"a", mat}, {"b", mat}, {"e", eq(a, b)},
                                   {"f", arrow(mat, mat)}}, eq(f(a), f(b)))),
        assume("matrixPSDTransport", pi({{"a", mat}, {"b", mat}},
            arrow(eq(a, b), arrow(psd(a), psd(b))))),
        assume("matrixSubAdd", pi({{"a", mat}, {"b", mat}}, eq(add(sub(a, b), b), a))),
        assume("outerPSD", pi("x", vec, psd(outer(x, x)))),
        {"continuousMatrix", pi({{"T", dur}, {"f", matrix_curve}}, type())},
        {"continuousVector", pi({{"T", dur}, {"f", vector_curve}}, type())},
        {"continuouslyDifferentiable", pi({{"T", dur}, {"f", matrix_curve}, {"g", matrix_curve}}, type())},
        {"integral", pi({{"T", dur}, {"f", matrix_curve}}, mat)},
        assume("outerContinuous", pi({{"T", dur}, {"u", vector_curve}},
            arrow(vector_cont(length, u), cont(length, density)))),
        assume("derivativeContinuous", pi({{"T", dur}, {"f", matrix_curve}, {"g", matrix_curve}},
            arrow(c1(length, f, g), cont(length, g)))),
        assume("addContinuous", pi({{"T", dur}, {"f", matrix_curve}, {"g", matrix_curve}},
            arrow(cont(length, f), arrow(cont(length, g),
                cont(length, lam("t", time(length), add(f(t), g(t)))))))),
        assume("integralAdd", pi({{"T", dur}, {"f", matrix_curve}, {"g", matrix_curve}},
            arrow(cont(length, f), arrow(cont(length, g),
                eq(integral(length, lam("t", time(length), add(f(t), g(t)))),
                   add(integral(length, f), integral(length, g))))))),
        assume("fundamentalTheorem", pi({{"T", dur}, {"f", matrix_curve}, {"g", matrix_curve}},
            arrow(c1(length, f, g), eq(integral(length, g), sub(f(end(length)), f(start(length))))))),
        assume("integralPreservesPSD", pi({{"T", dur}, {"f", matrix_curve}},
            arrow(cont(length, f), arrow(pi("t", time(length), psd(f(t))), psd(integral(length, f))))))
    }, {
        {"T", dur}, {"M", matrix_curve}, {"Mdot", matrix_curve}, {"u", vector_curve}, {"v", vector_curve},
        {"uContinuous", vector_cont(length, u)}, {"MRegular", c1(length, m, mdot)},
        {"law", pi("t", time(length), eq(mdot(t), sub(outer(w(t), w(t)), density(t))))}
    }, goal};

    // Derive a reusable pointwise lemma: a = x xᵀ − b implies a + b ⪰ 0.
    const auto xx = outer(x, x);
    const auto factor = in_context(MatrixStep{a, sub(xx, b), v("law")},
        [&](T q) { return add(q, b); })
        .then({add(sub(xx, b), b), xx, c("matrixSubAdd")(xx, b)});
    const auto args = {Binding{"a", mat}, Binding{"b", mat}, Binding{"x", vec},
                       Binding{"law", eq(a, sub(xx, b))}};
    Proof proof{{{"outerDifferencePSD", pi(args, psd(add(a, b))),
        lam(args, c("matrixPSDTransport")(xx, add(a, b), factor.reversed().proof, c("outerPSD")(x)))}}, {}};

    const auto point_curve = lam("t", time(length), add(mdot(t), density(t)));
    const auto point_psd = lam("t", time(length),
        c("outerDifferencePSD")(mdot(t), density(t), w(t), v("law")(t)));
    const auto regularity = v("MRegular");
    const auto u_regular = c("outerContinuous")(length, u, v("uContinuous"));
    const auto derivative_regular = c("derivativeContinuous")(length, m, mdot, regularity);
    const auto point_regular = c("addContinuous")(length, mdot, density, derivative_regular, u_regular);
    const auto integral_positive = c("integralPreservesPSD")(length, point_curve, point_regular, point_psd);
    const auto integrated_density = integral(length, density);
    const auto integrated_derivative = integral(length, mdot);
    const auto integrated_equation = MatrixStep{integral(length, point_curve),
        add(integrated_derivative, integrated_density),
        c("integralAdd")(length, mdot, density, derivative_regular, u_regular)}
        .then(in_context(MatrixStep{integrated_derivative, change,
            c("fundamentalTheorem")(length, m, mdot, regularity)},
            [&](T q) { return add(q, integrated_density); }));
    proof.term = c("matrixPSDTransport")(integrated_equation.from, integrated_equation.to,
                                         integrated_equation.proof, integral_positive);
    examples.push_back({"continuous-evolution", problem, proof});
    examples.push_back({"continuous-added-bound", problem,
        {{assume("assertMatrixBound", pi({{"T", dur}, {"M", matrix_curve}, {"u", vector_curve}}, goal))},
         c("assertMatrixBound")(length, m, u)}, Status::reject});
}

void path_examples(std::vector<Example>& examples) {
    const auto state = c("State"), edge = c("AllowedEdge"), path = c("Path");
    const auto prop = c("PathProposition"), holds = c("PathProof");
    const auto empty = c("emptyPath"), extend = c("extendPath");
    const auto origin = v("origin"), u = v("u"), w = v("w"), q = v("q"), e = v("e"), M = v("M");
    const auto invariant = v("I"), initial = v("initial"), keep = v("keep");
    const auto motive = pi({{"w", state}, {"q", path(origin, w)}}, prop);
    const auto induction_step = pi({{"u", state}, {"w", state}, {"q", path(origin, u)},
        {"e", edge(u, w)}}, arrow(holds(M(u, q)), holds(M(w, extend(origin, u, w, q, e)))));
    const auto all_paths = pi({{"w", state}, {"q", path(origin, w)}}, holds(M(w, q)));
    const auto keep_type = pi({{"u", state}, {"w", state}, {"e", edge(u, w)}},
        arrow(holds(invariant(u)), holds(invariant(w))));
    const Problem problem{{
        {"State", type()}, {"PathProposition", type()},
        {"PathProof", pi("P", prop, type())},
        {"AllowedEdge", pi({{"u", state}, {"w", state}}, type())},
        {"Path", pi({{"u", state}, {"w", state}}, type())},
        assume("emptyPath", pi("origin", state, path(origin, origin))),
        assume("extendPath", pi({{"origin", state}, {"u", state}, {"w", state},
            {"q", path(origin, u)}, {"e", edge(u, w)}}, path(origin, w))),
        assume("pathInduction", pi({{"origin", state}, {"M", motive}},
            arrow(holds(M(origin, empty(origin))), arrow(induction_step, all_paths))))
    }, {
        {"origin", state}, {"I", arrow(state, prop)}, {"initial", holds(invariant(origin))},
        {"keep", keep_type}
    }, pi({{"w", state}, {"q", path(origin, w)}}, holds(invariant(w)))};

    const auto lifted_invariant = lam({{"w", state}, {"q", path(origin, w)}}, invariant(w));
    const auto step = lam({{"u", state}, {"w", state}, {"q", path(origin, u)},
        {"e", edge(u, w)}, {"ih", holds(invariant(u))}}, keep(u, w, e, v("ih")));
    examples.push_back({"finite-state-evolution", problem,
        {{}, c("pathInduction")(origin, lifted_invariant, initial, step)}});
    examples.push_back({"finite-state-single-path", problem,
        {{}, lam({{"w", state}, {"e", edge(origin, w)}}, keep(origin, w, e, initial))},
        Status::reject});
}

void representation_examples(std::vector<Example>& examples) {
    const auto real = c("Real"), prop = c("RealProposition"), pf = c("RealProof");
    const auto en = c("realEqual"), le = c("realLe"), add = c("realAdd"), sub = c("realSub");
    const auto mul = c("realMul"), neg = c("realNeg"), abs = c("realAbs");
    const auto zero = c("realZero"), one = c("realOne");
    const auto negative_one = neg(one);
    const auto square = c("scoreSquare"), A = c("memberA"), B = c("memberB"), H = c("upperBound");
    const auto implies = c("realImplies"), all = c("realForall");
    const auto both = c("realAnd"), exists = c("realExists");
    const auto imp_intro = c("realImpliesIntro"), all_intro = c("realForallIntro");
    const auto both_intro = c("realAndIntro"), exists_intro = c("realExistsIntro");
    const auto x = v("x"), y = v("y"), a = v("a"), b = v("b"), u = v("u");
    const auto P = v("P"), Q = v("Q"), F = v("F"), phi = v("phi");
    const auto real_fun = arrow(real, real), real_predicate = arrow(real, prop);
    const auto upper_on = [&](T set, T fun, T bound) {
        return pi("x", real, arrow(pf(set(x)), pf(le(fun(x), bound))));
    };
    const auto residual = [&](T fun) { return lam("x", real, sub(square(x), fun(x))); };
    const auto witness_at = [&](T bound) {
        return lam("x", real, both(A(x), both(B(x), en(square(x), bound))));
    };
    const auto at_maximum = lam("u", real, both(H(u), exists(witness_at(u))));
    const auto goal = pf(exists(at_maximum));

    Problem problem{{
        {"Real", type()}, {"RealProposition", type()}, {"RealProof", pi("P", prop, type())},
        {"realEqual", arrow(real, arrow(real, prop))}, {"realLe", arrow(real, arrow(real, prop))},
        {"realNeg", arrow(real, real)}, {"realAbs", arrow(real, real)}, {"realAdd", arrow(real, arrow(real, real))},
        {"realSub", arrow(real, arrow(real, real))}, {"realMul", arrow(real, arrow(real, real))},
        {"realZero", real}, {"realOne", real},
        {"realImplies", arrow(prop, arrow(prop, prop))}, {"realForall", arrow(real_predicate, prop)},
        {"realAnd", arrow(prop, arrow(prop, prop))}, {"realExists", arrow(real_predicate, prop)},
        assume("realImpliesIntro", pi({{"P", prop}, {"Q", prop}},
            arrow(arrow(pf(P), pf(Q)), pf(implies(P, Q))))),
        assume("realForallIntro", pi("P", real_predicate, arrow(pi("x", real, pf(P(x))), pf(all(P))))),
        assume("realAndIntro", pi({{"P", prop}, {"Q", prop}}, arrow(pf(P), arrow(pf(Q), pf(both(P, Q)))))),
        assume("realExistsIntro", pi({{"P", real_predicate}, {"x", real}}, arrow(pf(P(x)), pf(exists(P))))),
        assume("realEqRefl", pi("x", real, pf(en(x, x)))),
        assume("realEqSym", pi({{"x", real}, {"y", real}}, arrow(pf(en(x, y)), pf(en(y, x))))),
        assume("realEqTransport", pi({{"x", real}, {"y", real}, {"P", real_predicate}},
            arrow(pf(en(x, y)), arrow(pf(P(x)), pf(P(y)))))),
        assume("realLeRefl", pi("x", real, pf(le(x, x)))),
        assume("realZeroLeOne", pf(le(zero, one))),
        assume("realLeAdd", pi({{"x", real}, {"y", real}, {"a", real}, {"b", real}},
            arrow(pf(le(x, a)), arrow(pf(le(y, b)), pf(le(add(x, y), add(a, b))))))),
        assume("realLeSubRight", pi({{"x", real}, {"y", real}, {"a", real}},
            arrow(pf(le(x, y)), pf(le(sub(x, a), sub(y, a)))))),
        assume("realAddSubCancel", pi({{"x", real}, {"y", real}}, pf(en(add(x, sub(y, x)), y)))),
        assume("realAddZero", pi("x", real, pf(en(add(x, zero), x)))),
        assume("realZeroAdd", pi("x", real, pf(en(add(zero, x), x)))),
        assume("realSubZero", pi("x", real, pf(en(sub(x, zero), x)))),
        assume("realSubSame", pi("x", real, pf(en(sub(x, x), zero)))),
        assume("realSubSum", pi({{"x", real}, {"a", real}, {"b", real}},
            pf(en(sub(x, add(a, b)), sub(sub(x, a), b))))),
        assume("realSubAsAddNeg", pi({{"x", real}, {"y", real}}, pf(en(sub(x, y), add(x, neg(y)))))),
        assume("realZeroMul", pi("x", real, pf(en(mul(zero, x), zero)))),
        assume("realOneMul", pi("x", real, pf(en(mul(one, x), x)))),
        assume("realMulZero", pi("x", real, pf(en(mul(x, zero), zero)))),
        assume("realMulOne", pi("x", real, pf(en(mul(x, one), x)))),
        assume("realMulNegRight", pi({{"x", real}, {"y", real}}, pf(en(mul(x, neg(y)), neg(mul(x, y)))))),
        assume("realNegNeg", pi("x", real, pf(en(neg(neg(x)), x)))),
        assume("realNegNegMul", pi({{"x", real}, {"y", real}}, pf(en(mul(neg(x), neg(y)), mul(x, y))))),
        assume("realAbsZero", pf(en(abs(zero), zero))),
        assume("realZeroLeAbs", pi("x", real, pf(le(zero, abs(x))))),
        assume("realLeAbs", pi("x", real, pf(le(x, abs(x))))),
        assume("realNegLeAbs", pi("x", real, pf(le(neg(x), abs(x))))),
        assume("realAbsCases", pi({{"x", real}, {"P", prop}},
            arrow(arrow(pf(en(abs(x), x)), pf(P)), arrow(arrow(pf(en(abs(x), neg(x))), pf(P)), pf(P))))),
        {"scoreSquare", real_fun, lam("x", real, mul(x, x))},
        {"memberA", real_predicate, lam("x", real, en(x, zero))},
        {"memberB", real_predicate},
        assume("bContainsNegativeOne", pf(B(negative_one))),
        assume("bContainsZero", pf(B(zero))), assume("bContainsOne", pf(B(one))),
        assume("bFiniteUpper", pi({{"F", real_fun}, {"u", real}},
            arrow(pf(le(F(negative_one), u)), arrow(pf(le(F(zero), u)), arrow(pf(le(F(one), u)),
                upper_on(B, F, u)))))),
        {"upperBound", real_predicate, lam("u", real,
            all(lam("x", real, implies(A(x), implies(B(x), le(square(x), u))))))}
    }, {}, goal};

    const auto eq_refl = c("realEqRefl"), eq_sym = c("realEqSym"), transport = c("realEqTransport");
    const auto le_refl = c("realLeRefl"), le_add = c("realLeAdd"), cancel = c("realAddSubCancel");
    const auto under_first = [&](T from, T to, T fixed, T equal, T evidence) {
        return transport(from, to, lam("z", real, le(v("z"), fixed)), equal, evidence);
    };
    const auto under_second = [&](T from, T to, T fixed, T equal, T evidence) {
        return transport(from, to, lam("z", real, le(fixed, v("z"))), equal, evidence);
    };
    const auto split_bound = c("boundFromSeparateMaxima");
    const auto upper_a = upper_on(A, phi, a);
    const auto upper_b = upper_on(B, residual(phi), b);
    const auto bound = add(a, b);
    const auto a_x = v("ax"), b_x = v("bx"), fa = v("fa"), fb = v("fb");
    const auto bound_at = le(square(x), bound);
    const auto sum_evidence = le_add(phi(x), residual(phi)(x), a, b, fa(x, a_x), fb(x, b_x));
    const auto at_evidence = under_first(add(phi(x), residual(phi)(x)), square(x), bound,
                                        cancel(phi(x), square(x)), sum_evidence);
    const auto upper_formula = lam("x", real, implies(A(x), implies(B(x), le(square(x), bound))));
    const auto upper_body = all_intro(upper_formula, lam("x", real,
        imp_intro(A(x), implies(B(x), bound_at), lam("ax", pf(A(x)),
            imp_intro(B(x), bound_at, lam("bx", pf(B(x)), at_evidence))))));
    Proof proof{{
        {"boundFromSeparateMaxima", pi({{"phi", real_fun}, {"a", real}, {"b", real}},
            arrow(upper_a, arrow(upper_b, pf(H(bound))))),
         lam({{"phi", real_fun}, {"a", real}, {"b", real}, {"fa", upper_a}, {"fb", upper_b}}, upper_body)},
        {"affineFamily", arrow(real, arrow(real, real_fun)),
            lam({{"a", real}, {"b", real}, {"x", real}}, add(mul(a, x), b))},
        {"quadratic", real_fun, lam("x", real, square(x))}
    }, {}};

    const auto affine_family = c("affineFamily"), quadratic = c("quadratic");
    const auto family = affine_family(a, b), family_score = residual(family);
    const auto height = add(one, abs(a)), family_b_max = sub(height, b);
    const auto compose_equal = [&](T from, T through, T to, T first, T second) {
        return transport(through, to, lam("z", real, en(from, v("z"))), second, first);
    };
    const auto congruent = [&](T from, T to, T equal, auto expression) {
        return transport(from, to, lam("z", real, en(expression(from), expression(v("z")))),
                         equal, eq_refl(expression(from)));
    };
    const auto equal_after_add_b = [&](T from, T to, T equal) {
        return congruent(from, to, equal, [&](T q) { return add(q, b); });
    };
    const auto equals_intercept = compose_equal(family(zero), add(zero, b), b,
        equal_after_add_b(mul(a, zero), zero, c("realMulZero")(a)), c("realZeroAdd")(b));

    const auto at_zero = c("realZeroMul")(zero), at_one = c("realOneMul")(one);
    const auto at_negative_one = compose_equal(square(negative_one), square(one), one,
        c("realNegNegMul")(one, one), at_one);
    const auto center = sub(zero, b);
    const auto center_residual = transport(family(zero), b,
        lam("z", real, en(family_score(zero), sub(zero, v("z")))), equals_intercept,
        congruent(square(zero), zero, at_zero, [&](T q) { return sub(q, family(zero)); }));
    const auto left_value = sub(add(one, a), b), right_value = sub(add(one, neg(a)), b);
    const auto mul_at_left = compose_equal(mul(a, negative_one), neg(mul(a, one)), neg(a),
        c("realMulNegRight")(a, one),
        congruent(mul(a, one), a, c("realMulOne")(a), [&](T q) { return neg(q); }));

    // At either endpoint, expand 1 - (a*x + b) to (1 + (-a*x)) - b.
    const auto endpoint_residual = [&](T site, T square_eq, T slope, T mul_eq) {
        const auto site_to_expanded = transport(family(site), add(slope, b),
            lam("z", real, en(family_score(site), sub(one, v("z")))),
            equal_after_add_b(mul(a, site), slope, mul_eq),
            congruent(square(site), one, square_eq, [&](T q) { return sub(q, family(site)); }));
        const auto expanded_to_split = compose_equal(family_score(site), sub(one, add(slope, b)),
            sub(sub(one, slope), b), site_to_expanded, c("realSubSum")(one, slope, b));
        return compose_equal(family_score(site), sub(sub(one, slope), b), sub(add(one, neg(slope)), b),
            expanded_to_split, congruent(sub(one, slope), add(one, neg(slope)),
                c("realSubAsAddNeg")(one, slope), [&](T q) { return sub(q, b); }));
    };
    const auto left_residual = compose_equal(family_score(negative_one), sub(add(one, neg(neg(a))), b),
        left_value, endpoint_residual(negative_one, at_negative_one, neg(a), mul_at_left),
        congruent(neg(neg(a)), a, c("realNegNeg")(a), [&](T q) { return sub(add(one, q), b); }));
    const auto right_residual = endpoint_residual(one, at_one, a, c("realMulOne")(a));

    const auto family_A = upper_on(A, family, b);
    const auto family_B = upper_on(B, family_score, family_b_max);
    const auto family_upper_A = lam({{"x", real}, {"ax", pf(A(x))}},
        transport(zero, x, lam("z", real, le(family(v("z")), b)), eq_sym(x, zero, a_x),
            under_first(b, family(zero), b, eq_sym(family(zero), b, equals_intercept), le_refl(b))));
    const auto family_site_bound = [&](T site, T value, T site_eq, T unshifted, T unshifted_bound) {
        return under_first(value, family_score(site), family_b_max,
            eq_sym(family_score(site), value, site_eq),
            c("realLeSubRight")(unshifted, height, b, unshifted_bound));
    };
    const auto zero_le_height = under_first(add(zero, zero), zero, height, c("realZeroAdd")(zero),
        le_add(zero, zero, one, abs(a), c("realZeroLeOne"), c("realZeroLeAbs")(a)));
    const auto family_upper_B = c("bFiniteUpper")(family_score, family_b_max,
        family_site_bound(negative_one, left_value, left_residual, add(one, a),
            le_add(one, a, one, abs(a), le_refl(one), c("realLeAbs")(a))),
        family_site_bound(zero, center, center_residual, zero, zero_le_height),
        family_site_bound(one, right_value, right_residual, add(one, neg(a)),
            le_add(one, neg(a), one, abs(a), le_refl(one), c("realNegLeAbs")(a))));
    proof.defs.push_back({"affineFamilyUpperA", pi({{"a", real}, {"b", real}}, family_A),
        lam({{"a", real}, {"b", real}}, family_upper_A)});
    proof.defs.push_back({"affineFamilyUpperB", pi({{"a", real}, {"b", real}}, family_B),
        lam({{"a", real}, {"b", real}}, family_upper_B)});

    const auto attains_on = [&](T set, T fun, T value) {
        return lam("x", real, both(set(x), en(fun(x), value)));
    };
    const auto attains_a = attains_on(A, family, b);
    const auto attains_b = attains_on(B, family_score, family_b_max);
    const auto attest = [&](T set, T fun, T value, T site, T member, T equality) {
        return exists_intro(attains_on(set, fun, value), site,
            both_intro(set(site), en(fun(site), value), member, equality));
    };
    const auto choose_site = [&](T site, T signed_a, T site_eq, T membership) {
        const auto eval = compose_equal(family_score(site), sub(add(one, signed_a), b), family_b_max, site_eq,
            congruent(signed_a, abs(a), eq_sym(abs(a), signed_a, v("absCase")),
                      [&](T q) { return sub(add(one, q), b); }));
        return lam("absCase", pf(en(abs(a), signed_a)), attest(B, family_score, family_b_max, site, membership, eval));
    };
    proof.defs.push_back({"affineFamilyAttainsA", pi({{"a", real}, {"b", real}}, pf(exists(attains_a))),
        lam({{"a", real}, {"b", real}}, attest(A, family, b, zero, eq_refl(zero), equals_intercept))});
    proof.defs.push_back({"affineFamilyAttainsB", pi({{"a", real}, {"b", real}}, pf(exists(attains_b))),
        lam({{"a", real}, {"b", real}}, c("realAbsCases")(a, exists(attains_b),
            choose_site(negative_one, a, left_residual, c("bContainsNegativeOne")),
            choose_site(one, neg(a), right_residual, c("bContainsOne"))))});

    const auto family_sum = add(b, family_b_max);
    proof.defs.push_back({"affineFamilyValue", pi({{"a", real}, {"b", real}}, pf(en(family_sum, height))),
        lam({{"a", real}, {"b", real}}, cancel(b, height))});
    const auto height_ge_one = under_first(add(one, zero), one, height, c("realAddZero")(one),
        le_add(one, zero, one, abs(a), le_refl(one), c("realZeroLeAbs")(a)));
    proof.defs.push_back({"affineFamilyLeastValue", pi({{"a", real}, {"b", real}}, pf(le(one, family_sum))),
        lam({{"a", real}, {"b", real}}, under_second(height, family_sum, one,
            eq_sym(family_sum, height, c("affineFamilyValue")(a, b)), height_ge_one))});

    const auto affine = affine_family(zero, zero);
    const auto affine_score = residual(affine), quadratic_score = residual(quadratic);
    const auto specialized_height = add(one, abs(zero));
    const auto specialized_b = sub(specialized_height, zero);
    const auto specialized_height_is_one = compose_equal(specialized_height, add(one, zero), one,
        congruent(abs(zero), zero, c("realAbsZero"), [&](T q) { return add(one, q); }), c("realAddZero")(one));
    const auto specialized_b_is_one = compose_equal(specialized_b, specialized_height, one,
        c("realSubZero")(specialized_height), specialized_height_is_one);
    const auto affine_A0 = c("affineFamilyUpperA")(zero, zero);
    const auto affine_B1 = lam({{"x", real}, {"bx", pf(B(x))}},
        under_second(specialized_b, one, affine_score(x), specialized_b_is_one,
            c("affineFamilyUpperB")(zero, zero, x, b_x)));
    const auto quadratic_A0 = lam({{"x", real}, {"ax", pf(A(x))}},
        transport(zero, x, lam("z", real, le(square(v("z")), zero)), eq_sym(x, zero, a_x),
            under_first(zero, square(zero), zero, eq_sym(square(zero), zero, at_zero), le_refl(zero))));
    const auto quadratic_B0 = lam({{"x", real}, {"bx", pf(B(x))}},
        under_first(zero, quadratic_score(x), zero,
            eq_sym(quadratic_score(x), zero, c("realSubSame")(square(x))), le_refl(zero)));
    proof.defs.push_back({"affineOnA", upper_on(A, affine, zero), affine_A0});
    proof.defs.push_back({"affineOnB", upper_on(B, affine_score, one), affine_B1});
    proof.defs.push_back({"quadraticOnA", upper_on(A, quadratic, zero), quadratic_A0});
    proof.defs.push_back({"quadraticOnB", upper_on(B, quadratic_score, zero), quadratic_B0});

    // Zero witnesses both of the quadratic certificate's maxima.
    proof.defs.push_back({"quadraticAttainsA", pf(exists(attains_on(A, quadratic, zero))),
        attest(A, quadratic, zero, zero, eq_refl(zero), at_zero)});
    proof.defs.push_back({"quadraticAttainsB", pf(exists(attains_on(B, quadratic_score, zero))),
        attest(B, quadratic_score, zero, zero, c("bContainsZero"), c("realSubSame")(square(zero)))});

    const auto shift_upper = [&](T from, T to, T equal, T evidence) {
        return transport(from, to, lam("z", real, H(v("z"))), equal, evidence);
    };
    const auto affine_bound = shift_upper(add(zero, one), one, c("realZeroAdd")(one),
        split_bound(affine, zero, one, c("affineOnA"), c("affineOnB")));
    const auto quadratic_bound = shift_upper(add(zero, zero), zero, c("realZeroAdd")(zero),
        split_bound(quadratic, zero, zero, c("quadraticOnA"), c("quadraticOnB")));
    proof.defs.push_back({"affineUpperOne", pf(H(one)), affine_bound});
    proof.defs.push_back({"quadraticUpperZero", pf(H(zero)), quadratic_bound});

    const auto maximum = [&](T claim, T upper) {
        const auto scoring_at = en(square(zero), claim);
        const auto memberships_and_score = both_intro(A(zero), both(B(zero), scoring_at),
            eq_refl(zero), both_intro(B(zero), scoring_at, c("bContainsZero"), at_zero));
        const auto attained = exists_intro(witness_at(claim), zero, memberships_and_score);
        return exists_intro(at_maximum, claim,
            both_intro(H(claim), exists(witness_at(claim)), upper, attained));
    };
    proof.term = maximum(zero, c("quadraticUpperZero"));
    examples.push_back({"representation-evolution", problem, proof});
    auto old_upper = problem;
    old_upper.goal = pf(H(one));
    examples.push_back({"representation-retains-upper-one", old_upper, {proof.defs, c("affineUpperOne")}});
    auto tighter_upper = problem;
    tighter_upper.goal = pf(H(zero));
    examples.push_back({"representation-tightens-upper-zero", tighter_upper, {proof.defs, c("quadraticUpperZero")}});

    // An independently stated judgment checks that the entire affine family
    // has the claimed two maxima, value formula, and minimum certificate value.
    const auto affine_formula = lam("x", real, add(mul(a, x), b));
    const auto affine_residual_formula = residual(affine_formula);
    const auto exact_upper_formula = [&](T set, T fun, T value) {
        return lam("x", real, implies(set(x), le(fun(x), value)));
    };
    const auto exact_maximum = [&](T set, T fun, T value) {
        return both(all(exact_upper_formula(set, fun, value)), exists(attains_on(set, fun, value)));
    };
    const auto exact_evidence = [&](T set, T fun, T value, T upper, T attained) {
        const auto formula = exact_upper_formula(set, fun, value);
        const auto all_upper = all_intro(formula, lam("x", real,
            imp_intro(set(x), le(fun(x), value), upper(x))));
        return both_intro(all(formula), exists(attains_on(set, fun, value)), all_upper, attained);
    };
    const auto max_a = exact_maximum(A, affine_formula, b);
    const auto max_b = exact_maximum(B, affine_residual_formula, family_b_max);
    const auto value_formula = en(family_sum, height), minimum_formula = le(one, family_sum);
    const auto family_result = both(max_a, both(max_b, both(value_formula, minimum_formula)));
    auto affine_problem = problem;
    affine_problem.goal = pi({{"a", real}, {"b", real}}, pf(family_result));
    const auto exact_a = exact_evidence(A, affine_formula, b,
        c("affineFamilyUpperA")(a, b), c("affineFamilyAttainsA")(a, b));
    const auto exact_b = exact_evidence(B, affine_residual_formula, family_b_max,
        c("affineFamilyUpperB")(a, b), c("affineFamilyAttainsB")(a, b));
    const auto value_proof = both_intro(value_formula, minimum_formula,
        c("affineFamilyValue")(a, b), c("affineFamilyLeastValue")(a, b));
    const auto family_evidence = lam({{"a", real}, {"b", real}},
        both_intro(max_a, both(max_b, both(value_formula, minimum_formula)), exact_a,
            both_intro(max_b, both(value_formula, minimum_formula), exact_b, value_proof)));
    examples.push_back({"representation-affine-family", affine_problem, {proof.defs, family_evidence}});

    examples.push_back({"representation-upper-one-unattained", problem,
        {proof.defs, maximum(one, c("affineUpperOne"))}, Status::reject});
    auto mixed = problem;
    mixed.goal = pf(H(add(zero, zero)));
    examples.push_back({"representation-mixed-candidates", mixed,
        {proof.defs, split_bound(affine, zero, zero, c("affineOnA"), c("quadraticOnB"))}, Status::reject});
}

} // namespace

std::vector<Example> spec_examples() {
    std::vector<Example> examples;
    shared_examples(examples);
    continuous_examples(examples);
    path_examples(examples);
    representation_examples(examples);
    return examples;
}
} // namespace horos
