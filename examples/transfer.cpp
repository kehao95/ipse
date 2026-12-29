#include "examples.hpp"

namespace horos {
namespace {

const T real = c("Real"), zero = c("Zero"), one = c("One");
const T two = c("Two"), four = c("Four"), half = c("HalfOne");
const T minus_two = c("MinusTwo"), absurd = c("False");
const T bits = c("Bits"), nat = c("Nat"), empty = c("EmptyBits");
const T nat_zero = c("NatZero");
const T signed_obs = c("SignedObs"), sign = c("Sign");
const T negative = c("Negative"), positive = c("Positive"), zero_sign = c("ZeroSign");

T eq(T x, T y) { return c("EqR")(x, y); }
T le(T x, T y) { return c("Le")(x, y); }
T lt(T x, T y) { return c("Lt")(x, y); }
T add(T x, T y) { return c("Add")(x, y); }
T neg(T x) { return c("Neg")(x); }
T mul(T x, T y) { return c("Mul")(x, y); }
T abs(T x) { return c("Abs")(x); }
T dist(T x, T y) { return c("Dist")(x, y); }
T max(T x, T y) { return c("Max")(x, y); }

T eq_nat(T x, T y) { return c("EqNat")(x, y); }
T count(T s) { return c("Count")(s); }
T last(T s) { return c("Last")(s); }
T valid_bits(T s) { return c("Nonempty")(s); }
T snoc_zero(T s) { return c("SnocZero")(s); }
T snoc_one(T s) { return c("SnocOne")(s); }
T succ(T n) { return c("Succ")(n); }
T sq(T x) { return c("Square")(x); }
T with_sign(T x) { return c("ObserveSigned")(x); }
T sign_of(T x) { return c("SignOf")(x); }
T eq_sign(T x, T y) { return c("EqSign")(x, y); }
T eq_signed(T x, T y) { return c("EqSignedObs")(x, y); }
T attach_sign(T magnitude, T s) { return c("WithSign")(magnitude, s); }
T square_part(T observation) { return c("SquarePart")(observation); }
T sign_part(T observation) { return c("SignPart")(observation); }
T apply_sign(T s, T magnitude) { return c("ApplySign")(s, magnitude); }

T eq_trans(T x, T y, T z, T xy, T yz) { return c("EqTrans")(x, y, z, xy, yz); }
T congruent(T f, T x, T y, T xy) { return c("CongR")(f, x, y, xy); }

T interval(T x, T claim) { return arrow(le(minus_two, x), arrow(le(x, two), claim)); }

std::vector<Decl> real_foundation() {
    const T x = v("x"), y = v("y"), z = v("z"), f = v("f");
    const T unary = arrow(real, real), binary = arrow(real, unary);
    const T relation = arrow(real, arrow(real, type()));

    return {
        {"Real", type()}, {"Zero", real}, {"One", real}, {"False", type()},
        {"EqR", relation}, {"Le", relation}, {"Lt", relation},
        {"Add", binary}, {"Neg", unary}, {"Mul", binary}, {"Abs", unary},
        {"Max", binary}, {"Half", unary},
        {"Dist", binary, lam({{"x", real}, {"y", real}}, abs(add(x, neg(y))))},
        {"Two", real, add(one, one)}, {"MinusTwo", real, neg(two)},
        {"Four", real, add(two, two)}, {"HalfOne", real, c("Half")(one)},

        assume("EqRefl", pi("x", real, eq(x, x))),
        assume("EqSym", pi({{"x", real}, {"y", real}}, arrow(eq(x, y), eq(y, x)))),
        assume("EqTrans", pi({{"x", real}, {"y", real}, {"z", real}},
              arrow(eq(x, y), arrow(eq(y, z), eq(x, z))))),
        assume("CongR", pi({{"f", unary}, {"x", real}, {"y", real}},
              arrow(eq(x, y), eq(f(x), f(y))))),
        assume("LeRefl", pi("x", real, le(x, x))),
        assume("LeTrans", pi({{"x", real}, {"y", real}, {"z", real}},
              arrow(le(x, y), arrow(le(y, z), le(x, z))))),
        assume("LeReplaceLeft", pi({{"x", real}, {"y", real}, {"z", real}},
              arrow(eq(x, y), arrow(le(x, z), le(y, z))))),
        assume("LeReplaceRight", pi({{"x", real}, {"y", real}, {"z", real}},
              arrow(eq(y, z), arrow(le(x, y), le(x, z))))),
        assume("LtClash", pi({{"x", real}, {"y", real}},
              arrow(lt(x, y), arrow(le(y, x), absurd)))),

        assume("DistanceTriangle", pi({{"x", real}, {"y", real}, {"z", real}},
              le(dist(x, z), add(dist(x, y), dist(y, z))))),
        assume("DistanceSymmetry", pi({{"x", real}, {"y", real}}, eq(dist(x, y), dist(y, x)))),
        assume("MaxLeft", pi({{"x", real}, {"y", real}}, le(x, max(x, y)))),
        assume("MaxRight", pi({{"x", real}, {"y", real}}, le(y, max(x, y)))),
        assume("MaxLt", pi({{"x", real}, {"y", real}, {"z", real}},
              arrow(lt(x, z), arrow(lt(y, z), lt(max(x, y), z))))),
        assume("AddLe", pi({{"x", real}, {"y", real}, {"s", real}, {"t", real}},
              arrow(le(x, v("s")), arrow(le(y, v("t")), le(add(x, y), add(v("s"), v("t"))))))),
        assume("CancelDoubleLe", pi({{"x", real}, {"y", real}},
              arrow(le(add(x, x), add(y, y)), le(x, y)))),
        assume("AddHalves", pi("x", real, eq(add(c("Half")(x), c("Half")(x)), x))),

        assume("ZeroLeOne", le(zero, one)),
        assume("AddNonnegative", pi({{"x", real}, {"y", real}},
              arrow(le(zero, x), arrow(le(zero, y), le(zero, add(x, y)))))),
        assume("NegNonnegative", pi("x", real, arrow(le(zero, x), le(neg(x), zero)))),
        assume("AddZero", pi("x", real, eq(add(x, zero), x))),
        assume("NegZero", eq(neg(zero), zero)),
        assume("NegNeg", pi("x", real, eq(neg(neg(x)), x))),
        assume("NegAdd", pi({{"x", real}, {"y", real}}, eq(neg(add(x, y)), add(neg(x), neg(y))))),
        assume("MulNegLeft", pi({{"x", real}, {"y", real}}, eq(mul(neg(x), y), neg(mul(x, y))))),
        assume("MulNegRight", pi({{"x", real}, {"y", real}}, eq(mul(x, neg(y)), neg(mul(x, y))))),
        assume("AbsNeg", pi("x", real, eq(abs(neg(x)), abs(x)))),
        assume("AbsNonnegative", pi("x", real, arrow(le(zero, x), eq(abs(x), x)))),
        assume("AbsBound", pi({{"x", real}, {"y", real}},
              arrow(le(neg(y), x), arrow(le(x, y), le(abs(x), y)))))
    };
}

// The count and last equations describe arbitrary strings built by snoc.
std::vector<Decl> bit_foundation() {
    auto signature = real_foundation();
    const T x = v("x"), y = v("y"), s = v("s"), f = v("f");
    signature.insert(signature.end(), {
        {"Bits", type()}, {"Nat", type()}, {"EmptyBits", bits}, {"NatZero", nat},
        {"SnocZero", arrow(bits, bits)}, {"SnocOne", arrow(bits, bits)},
        {"Succ", arrow(nat, nat)}, {"EqNat", arrow(nat, arrow(nat, type()))},
        {"Nonempty", arrow(bits, type())}, {"Count", arrow(bits, nat)}, {"Last", arrow(bits, real)},
        assume("CountEmpty", eq_nat(count(empty), nat_zero)),
        assume("CountZero", pi("s", bits, eq_nat(count(snoc_zero(s)), count(s)))),
        assume("CountOne", pi("s", bits, eq_nat(count(snoc_one(s)), succ(count(s))))),
        assume("LastZero", pi("s", bits, eq(last(snoc_zero(s)), zero))),
        assume("LastOne", pi("s", bits, eq(last(snoc_one(s)), one))),
        assume("NonemptyZero", pi("s", bits, valid_bits(snoc_zero(s)))),
        assume("NonemptyOne", pi("s", bits, valid_bits(snoc_one(s)))),
        assume("EqNatSym", pi({{"x", nat}, {"y", nat}}, arrow(eq_nat(x, y), eq_nat(y, x)))),
        assume("EqNatTrans", pi({{"x", nat}, {"y", nat}, {"z", nat}},
              arrow(eq_nat(x, y), arrow(eq_nat(y, v("z")), eq_nat(x, v("z")))))),
        assume("CongNat", pi({{"f", arrow(nat, nat)}, {"x", nat}, {"y", nat}},
              arrow(eq_nat(x, y), eq_nat(f(x), f(y))))),
        assume("CongCountPredictor", pi({{"f", arrow(nat, real)}, {"x", nat}, {"y", nat}},
              arrow(eq_nat(x, y), eq(f(x), f(y)))))
    });
    return signature;
}

std::vector<Decl> square_foundation() {
    auto signature = real_foundation();
    signature.push_back({"Square", arrow(real, real), lam("x", real, mul(v("x"), v("x")))});
    return signature;
}

std::vector<Decl> signed_foundation() {
    auto signature = square_foundation();
    const T f = v("f"), x = v("x"), y = v("y"), z = v("z");
    signature.insert(signature.end(), {
        {"Sign", type()}, {"SignedObs", type()},
        {"Negative", sign}, {"Positive", sign}, {"ZeroSign", sign},
        {"EqSign", arrow(sign, arrow(sign, type()))},
        {"EqSignedObs", arrow(signed_obs, arrow(signed_obs, type()))},
        {"SignOf", arrow(real, sign)}, {"WithSign", arrow(real, arrow(sign, signed_obs))},
        {"ObserveSigned", arrow(real, signed_obs), lam("x", real, attach_sign(sq(x), sign_of(x)))},
        assume("ZeroLtOne", lt(zero, one)),
        assume("AddPositive", pi({{"x", real}, {"y", real}},
              arrow(lt(zero, x), arrow(lt(zero, y), lt(zero, add(x, y)))))),
        assume("NegPositive", pi("x", real, arrow(lt(zero, x), lt(neg(x), zero)))),
        assume("SignNegative", pi("x", real, arrow(lt(x, zero), eq_sign(sign_of(x), negative)))),
        assume("SignPositive", pi("x", real, arrow(lt(zero, x), eq_sign(sign_of(x), positive)))),
        assume("SignZero", eq_sign(sign_of(zero), zero_sign)),
        assume("EqSignSym", pi({{"x", sign}, {"y", sign}}, arrow(eq_sign(x, y), eq_sign(y, x)))),
        assume("EqSignTrans", pi({{"x", sign}, {"y", sign}, {"z", sign}},
              arrow(eq_sign(x, y), arrow(eq_sign(y, z), eq_sign(x, z))))),
        assume("DifferentSigns", arrow(eq_sign(negative, positive), absurd)),
        assume("WithSignCongruence", pi({{"x", real}, {"y", real}, {"s", sign}, {"t", sign}},
              arrow(eq(x, y), arrow(eq_sign(v("s"), v("t")),
                    eq_signed(attach_sign(x, v("s")), attach_sign(y, v("t"))))))),
        assume("WithSignProject", pi({{"x", real}, {"y", real}, {"s", sign}, {"t", sign}},
              arrow(eq_signed(attach_sign(x, v("s")), attach_sign(y, v("t"))),
                    eq_sign(v("s"), v("t"))))),
        assume("CongSignedPredictor", pi({{"f", arrow(signed_obs, real)}, {"x", signed_obs}, {"y", signed_obs}},
              arrow(eq_signed(x, y), eq(f(x), f(y)))))
    });
    return signature;
}

std::vector<Decl> recovery_foundation() {
    auto signature = signed_foundation();
    const T f = v("f"), x = v("x"), a = v("a"), b = v("b"), y = v("y");
    const T s = v("s"), t = v("t");
    signature.insert(signature.end(), {
        {"SquarePart", arrow(signed_obs, real)}, {"SignPart", arrow(signed_obs, sign)},
        {"Sqrt", arrow(real, real)}, {"ApplySign", arrow(sign, arrow(real, real))},
        assume("SquareProjection", pi({{"x", real}, {"s", sign}}, eq(square_part(attach_sign(x, s)), x))),
        assume("SignProjection", pi({{"x", real}, {"s", sign}}, eq_sign(sign_part(attach_sign(x, s)), s))),
        assume("RootOfSquare", pi("x", real, eq(c("Sqrt")(sq(x)), abs(x)))),
        assume("ApplyNegative", pi("x", real, eq(apply_sign(negative, x), neg(x)))),
        assume("ApplyPositive", pi("x", real, eq(apply_sign(positive, x), x))),
        assume("ApplyZeroSign", pi("x", real, eq(apply_sign(zero_sign, x), zero))),
        assume("CongApplySign", pi({{"s", sign}, {"t", sign}, {"x", real}},
              arrow(eq_sign(s, t), eq(apply_sign(s, x), apply_sign(t, x))))),
        assume("CongToSign", pi({{"f", arrow(real, sign)}, {"x", real}, {"y", real}},
              arrow(eq(x, y), eq_sign(f(x), f(y))))),
        assume("AbsNegative", pi("x", real, arrow(lt(x, zero), eq(abs(x), neg(x))))),
        assume("LtImpliesLe", pi({{"x", real}, {"y", real}}, arrow(lt(x, y), le(x, y)))),
        // Real trichotomy specialized to an arbitrary equality as the conclusion.
        assume("CompareZero", pi({{"x", real}, {"a", real}, {"b", real}},
              arrow(arrow(lt(x, zero), eq(a, b)),
              arrow(arrow(eq(x, zero), eq(a, b)),
              arrow(arrow(lt(zero, x), eq(a, b)), eq(a, b))))))
    });
    return signature;
}

// Exported from the bit-string certificate and imported into the square cases.
Decl gap() {
    const T a = v("a"), b = v("b"), p = v("p"), q = v("q");
    const T left = dist(a, p), right = dist(b, q), m = max(left, right), total = dist(a, b);
    const T original_sum = add(left, dist(p, b)), moved_sum = add(left, dist(q, b));
    const T symmetric_sum = add(left, right);
    const T equal_predictions = eq(p, q);

    const T moved = c("LeReplaceRight")(total, original_sum, moved_sum,
        congruent(lam("x", real, add(left, dist(v("x"), b))), p, q, v("same")),
        c("DistanceTriangle")(a, p, b));
    const T symmetric = c("LeReplaceRight")(total, moved_sum, symmetric_sum,
        congruent(lam("x", real, add(left, v("x"))), dist(q, b), right, c("DistanceSymmetry")(q, b)), moved);
    const T bounded_sum = c("AddLe")(left, right, m, m, c("MaxLeft")(left, right), c("MaxRight")(left, right));
    const T body = c("LeTrans")(total, symmetric_sum, add(m, m), symmetric, bounded_sum);
    return {"HorosGap",
            pi({{"a", real}, {"b", real}, {"p", real}, {"q", real}}, arrow(equal_predictions, le(total, add(m, m)))),
            lam({{"a", real}, {"b", real}, {"p", real}, {"q", real}, {"same", equal_predictions}}, body)};
}

// The certificate chooses a witness pair and specializes the original
// universal small-error assumption at those two inputs.
T contradict_threshold(T a, T b, T p, T q, T threshold, T equal_predictions,
                       T distance_is_double_threshold, T first_small, T second_small) {
    const T left = dist(a, p), right = dist(b, q), m = max(left, right);
    const T total = dist(a, b), twice_threshold = add(threshold, threshold), twice_m = add(m, m);
    const T bounded = c("HorosGap")(a, b, p, q, equal_predictions);
    const T double_bound = c("LeReplaceLeft")(total, twice_threshold, twice_m,
                                             distance_is_double_threshold, bounded);
    return c("LtClash")(m, threshold, c("MaxLt")(left, right, threshold, first_small, second_small),
                        c("CancelDoubleLe")(threshold, m, double_bound));
}

Example bits_lower() {
    const T s = v("s"), f = v("predict"), all_small = v("allSmall");
    const T predictor = arrow(nat, real);
    const T premise = pi("s", bits, arrow(valid_bits(s), lt(dist(last(s), f(count(s))), half)));
    const T u = snoc_one(snoc_zero(empty)), w = snoc_zero(snoc_one(empty));
    const T count_u = count(u), count_w = count(w), one_nat = succ(nat_zero);
    const T count_zero = c("EqNatTrans")(count(snoc_zero(empty)), count(empty), nat_zero,
                                        c("CountZero")(empty), c("CountEmpty"));
    const T u_has_one = c("EqNatTrans")(count_u, succ(count(snoc_zero(empty))), one_nat, c("CountOne")(snoc_zero(empty)),
        c("CongNat")(c("Succ"), count(snoc_zero(empty)), nat_zero, count_zero));
    const T count_w_tail = c("EqNatTrans")(count_w, count(snoc_one(empty)), succ(count(empty)),
                                          c("CountZero")(snoc_one(empty)), c("CountOne")(empty));
    const T w_has_one = c("EqNatTrans")(count_w, succ(count(empty)), one_nat, count_w_tail,
        c("CongNat")(c("Succ"), count(empty), nat_zero, c("CountEmpty")));
    const T same_count = c("EqNatTrans")(count_u, one_nat, count_w, u_has_one,
                                        c("EqNatSym")(count_w, one_nat, w_has_one));

    const T a = last(u), b = last(w), p = f(count_u), q = f(count_w);
    const T first_last = congruent(lam("x", real, dist(v("x"), b)), a, one, c("LastOne")(snoc_zero(empty)));
    const T second_last = congruent(lam("x", real, dist(one, v("x"))), b, zero, c("LastZero")(snoc_one(empty)));
    const T subtract_zero = congruent(lam("x", real, abs(add(one, v("x")))), neg(zero), zero, c("NegZero"));
    const T abs_of_one = eq_trans(dist(one, zero), abs(add(one, zero)), abs(one), subtract_zero,
                                congruent(c("Abs"), add(one, zero), one, c("AddZero")(one)));
    const T distance_one = eq_trans(dist(a, b), dist(one, b), one, first_last,
        eq_trans(dist(one, b), dist(one, zero), one, second_last,
            eq_trans(dist(one, zero), abs(one), one, abs_of_one, c("AbsNonnegative")(one, c("ZeroLeOne")))));
    const T distance_is_double = eq_trans(dist(a, b), one, add(half, half), distance_one,
        c("EqSym")(add(half, half), one, c("AddHalves")(one)));
    const T contradiction = contradict_threshold(a, b, p, q, half,
        c("CongCountPredictor")(f, count_u, count_w, c("SameCount")), c("BitDistance"),
        all_small(u, c("NonemptyOne")(snoc_zero(empty))), all_small(w, c("NonemptyZero")(snoc_one(empty))));

    return {"observation-bits", {bit_foundation(), {}, pi("predict", predictor, arrow(premise, absurd))},
        {{gap(), {"SameCount", eq_nat(count_u, count_w), same_count},
                 {"BitDistance", eq(dist(a, b), add(half, half)), distance_is_double}},
         lam({{"predict", predictor}, {"allSmall", premise}}, contradiction)}};
}

T two_nonnegative() { return c("AddNonnegative")(one, one, c("ZeroLeOne"), c("ZeroLeOne")); }

Decl square_collision() {
    const T intermediate = neg(mul(two, minus_two)), twice_negated = neg(neg(sq(two)));
    const T move_right = congruent(c("Neg"), mul(two, minus_two), neg(sq(two)), c("MulNegRight")(two, two));
    return {"SquareCollision", eq(sq(minus_two), sq(two)),
            eq_trans(sq(minus_two), intermediate, sq(two), c("MulNegLeft")(two, minus_two),
                     eq_trans(intermediate, twice_negated, sq(two), move_right, c("NegNeg")(sq(two))))};
}

Decl interval_span() {
    return {"IntervalSpan", le(minus_two, two),
        c("LeTrans")(minus_two, zero, two, c("NegNonnegative")(two, two_nonnegative()), two_nonnegative())};
}

Decl endpoint_distance() {
    const T sum = add(minus_two, minus_two), nonnegative_four = c("AddNonnegative")(two, two, two_nonnegative(), two_nonnegative());
    const T abs_sum = congruent(c("Abs"), sum, neg(four), c("EqSym")(neg(four), sum, c("NegAdd")(two, two)));
    return {"EndpointDistance", eq(dist(minus_two, two), four),
        eq_trans(dist(minus_two, two), abs(neg(four)), four, abs_sum,
                 eq_trans(abs(neg(four)), abs(four), four, c("AbsNeg")(four), c("AbsNonnegative")(four, nonnegative_four)))};
}

enum class SquareMode { shared_predictor, signed_observation, split_predictor };

Example square_lower(SquareMode mode) {
    const T x = v("x"), f = v("predict"), all_small = v("allSmall");
    const bool signed_mode = mode == SquareMode::signed_observation;
    const bool split_mode = mode == SquareMode::split_predictor;
    const T shared_predictor = arrow(signed_mode ? signed_obs : real, real);
    const T predictor = split_mode ? arrow(real, shared_predictor) : shared_predictor;
    const T observe = signed_mode ? c("ObserveSigned") : c("Square");
    const auto prediction = [&](T input) { return split_mode ? f(input, observe(input)) : f(observe(input)); };
    const T u = minus_two, w = two;
    const T premise = pi("x", real, interval(x, lt(dist(x, prediction(x)), two)));
    auto defs = std::vector<Decl>{square_collision(), interval_span(), endpoint_distance()};
    T equal_predictions = congruent(f, sq(u), sq(w), c("SquareCollision"));
    const char* name = "observation-square";
    if (signed_mode) {
        // The squares really agree. The new observation also requires equal signs.
        const T su = sign_of(u), sw = sign_of(w), same_observation = v("sameObservation");
        const T two_positive = c("AddPositive")(one, one, c("ZeroLtOne"), c("ZeroLtOne"));
        const T u_negative = c("SignNegative")(u, c("NegPositive")(two, two_positive));
        const T w_positive = c("SignPositive")(w, two_positive);
        const T same_sign = c("WithSignProject")(sq(u), sq(w), su, sw, same_observation);
        const T neg_to_w = c("EqSignTrans")(negative, su, sw, c("EqSignSym")(su, negative, u_negative), same_sign);
        const T signs_clash = c("DifferentSigns")(c("EqSignTrans")(negative, sw, positive, neg_to_w, w_positive));
        const T observation_equal = eq_signed(with_sign(u), with_sign(w));
        defs.push_back({"SignedObservationsDiffer", arrow(observation_equal, absurd),
                        lam("sameObservation", observation_equal, signs_clash)});
        // The obsolete collision attempt supplies reflexivity at u for the second component.
        defs.push_back({"SignedCollision", eq_signed(with_sign(u), with_sign(w)),
            c("WithSignCongruence")(sq(u), sq(w), su, sw, c("SquareCollision"),
                c("EqSignTrans")(su, negative, su, u_negative, c("EqSignSym")(su, negative, u_negative)))});
        equal_predictions = c("CongSignedPredictor")(f, with_sign(u), with_sign(w), c("SignedCollision"));
        name = "observation-signed";
    }
    if (split_mode) {
        // The old congruence proof fixes the chosen function at u throughout.
        defs.push_back({"SplitPrediction", pi("predict", predictor, eq(prediction(u), prediction(w))),
            lam("predict", predictor, congruent(f(u), sq(u), sq(w), c("SquareCollision")))});
        equal_predictions = c("SplitPrediction")(f);
        name = "observation-split-predictor";
    }

    const T span = c("IntervalSpan");
    const T contradiction = contradict_threshold(u, w, prediction(u), prediction(w), two,
        equal_predictions, c("EndpointDistance"), all_small(u, c("LeRefl")(u), span), all_small(w, span, c("LeRefl")(w)));
    return {name, {signed_mode ? signed_foundation() : square_foundation(), {}, pi("predict", predictor, arrow(premise, absurd))},
        {defs, lam({{"predict", predictor}, {"allSmall", premise}}, contradiction)},
        signed_mode || split_mode ? Status::reject : Status::accept};
}

Example square_upper() {
    const T x = v("x"), zero_predictor = lam("observation", real, zero);
    const T left = le(minus_two, x), right = le(x, two), error = dist(x, zero_predictor(sq(x)));
    const T remove_neg_zero = congruent(lam("y", real, abs(add(x, v("y")))), neg(zero), zero, c("NegZero"));
    const T remove_add_zero = congruent(c("Abs"), add(x, zero), x, c("AddZero")(x));
    const T error_is_abs = eq_trans(error, abs(add(x, zero)), abs(x), remove_neg_zero, remove_add_zero);
    const T absolute_bound = c("AbsBound")(x, two, v("left"), v("right"));
    const T bound = c("LeReplaceLeft")(abs(x), error, two, c("EqSym")(error, abs(x), error_is_abs), absolute_bound);
    return {"observation-square-upper", {square_foundation(), {}, pi("x", real, interval(x, le(error, two)))},
        {{}, lam({{"x", real}, {"left", left}, {"right", right}}, bound)}};
}

T signed_magnitude_correct(T x) {
    const T magnitude = abs(x), s = sign_of(x), result = apply_sign(s, magnitude);
    const T below = v("below"), at_zero = v("atZero"), above = v("above");

    const T signed_negative = apply_sign(negative, magnitude);
    const T signed_positive = apply_sign(positive, magnitude);
    const T signed_zero = apply_sign(zero_sign, magnitude);

    const T abs_is_neg = c("AbsNegative")(x, below);
    const T neg_magnitude_is_x = eq_trans(neg(magnitude), neg(neg(x)), x,
        congruent(c("Neg"), magnitude, neg(x), abs_is_neg), c("NegNeg")(x));
    const T negative_case = eq_trans(result, signed_negative, x,
        c("CongApplySign")(s, negative, magnitude, c("SignNegative")(x, below)),
        eq_trans(signed_negative, neg(magnitude), x, c("ApplyNegative")(magnitude), neg_magnitude_is_x));

    const T positive_case = eq_trans(result, signed_positive, x,
        c("CongApplySign")(s, positive, magnitude, c("SignPositive")(x, above)),
        eq_trans(signed_positive, magnitude, x, c("ApplyPositive")(magnitude),
                 c("AbsNonnegative")(x, c("LtImpliesLe")(zero, x, above))));

    const T sx_is_zero_sign = c("EqSignTrans")(s, sign_of(zero), zero_sign,
        c("CongToSign")(c("SignOf"), x, zero, at_zero), c("SignZero"));
    const T zero_case = eq_trans(result, signed_zero, x,
        c("CongApplySign")(s, zero_sign, magnitude, sx_is_zero_sign),
        eq_trans(signed_zero, zero, x, c("ApplyZeroSign")(magnitude), c("EqSym")(x, zero, at_zero)));

    return c("CompareZero")(x, result, x, lam("below", lt(x, zero), negative_case),
        lam("atZero", eq(x, zero), zero_case), lam("above", lt(zero, x), positive_case));
}

Example signed_recovery() {
    const T x = v("x"), observation = v("observation"), sqrt = c("Sqrt");
    const T recovery = lam("observation", signed_obs, apply_sign(sign_part(observation), sqrt(square_part(observation))));
    const T received = with_sign(x), magnitude = sqrt(sq(x)), recovered = c("RecoverSigned")(received);
    const T with_square = apply_sign(sign_part(received), magnitude);
    const T with_projected_sign = apply_sign(sign_of(x), magnitude);
    const T signed_abs = apply_sign(sign_of(x), abs(x));

    const T project_square = congruent(lam("component", real, apply_sign(sign_part(received), sqrt(v("component")))),
        square_part(received), sq(x), c("SquareProjection")(sq(x), sign_of(x)));
    const T project_sign = c("CongApplySign")(sign_part(received), sign_of(x), magnitude,
        c("SignProjection")(sq(x), sign_of(x)));
    const T use_sqrt_square = congruent(c("ApplySign")(sign_of(x)), magnitude, abs(x), c("RootOfSquare")(x));
    const T exact = eq_trans(recovered, with_square, x, project_square,
        eq_trans(with_square, with_projected_sign, x, project_sign,
                 eq_trans(with_projected_sign, signed_abs, x, use_sqrt_square, signed_magnitude_correct(x))));

    const T goal = pi("x", real, interval(x, eq(recovery(received), x)));
    const T term = lam({{"x", real}, {"left", le(minus_two, x)}, {"right", le(x, two)}}, c("SignedRecoveryExact")(x));
    return {"observation-signed-recovery", {recovery_foundation(), {}, goal},
        {{{"RecoverSigned", arrow(signed_obs, real), recovery},
          {"SignedRecoveryExact", pi("x", real, eq(recovered, x)), lam("x", real, exact)}}, term}};
}

Example split_recovery() {
    const T x = v("x"), predictor = arrow(real, arrow(real, real));
    const T recovery = lam({{"input", real}, {"observation", real}}, v("input"));
    const T goal = pi("x", real, interval(x, eq(recovery(x, sq(x)), x)));
    const T exact = c("SplitRecoveryExact")(x);
    const T term = lam({{"x", real}, {"left", le(minus_two, x)}, {"right", le(x, two)}}, exact);
    return {"observation-split-recovery", {square_foundation(), {}, goal},
        {{{"RecoverSplit", predictor, recovery},
          {"SplitRecoveryExact", pi("x", real, eq(c("RecoverSplit")(x, sq(x)), x)), lam("x", real, c("EqRefl")(x))}}, term}};
}

} // namespace

std::vector<Example> transfer_examples() {
    return {bits_lower(), square_lower(SquareMode::shared_predictor), square_upper(),
            square_lower(SquareMode::signed_observation), square_lower(SquareMode::split_predictor),
            signed_recovery(), split_recovery()};
}

} // namespace horos
