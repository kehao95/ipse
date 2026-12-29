import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Discovery
import History

/-! EVOLUTION §5. A cut may have infinitely many rows and columns. Only the
    proposed list of observations is finite. All identities are over ℚ. -/
namespace Horos.Series

section Discovery

variable {U V : Type}

/-- Number of products in a separated representation. No linearity of the
    individual functions is assumed. This imposes no bound on nonlinear codes. -/
def Factors (R : U → V → ℚ) (n : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (a : ℕ → U → ℚ) (b : ℕ → V → ℚ),
    s.card = n ∧ ∀ u v, R u v = ∑ i ∈ s, a i u * b i v

def Covered (R : U → V → ℚ) (s : Finset ℕ) (y : ℕ → V) (b : ℕ → V → ℚ) : Prop :=
  ∀ u v, R u v = ∑ i ∈ s, R u (y i) * b i v

def residual (R : U → V → ℚ) (x : U) (y : V) (u : U) (v : V) : ℚ :=
  R u v - R u y * R x v / R x y

variable {R Q : U → V → ℚ} {x : U} {y : V} {n : ℕ} {ps : List V}

theorem pivot_zero (h : R x y ≠ 0) :
    (∀ u, residual R x y u y = 0) ∧ (∀ v, residual R x y x v = 0) := by
  constructor <;> intro <;> unfold residual <;> field_simp <;> ring

theorem zeros_persist {u : U} {v : V} :
    ((∀ a, R a v = 0) → ∀ a, residual R x y a v = 0) ∧
    ((∀ b, R u b = 0) → ∀ b, residual R x y u b = 0) := by
  constructor <;> intro h z <;> simp [residual, h]

/-- A counterexample uses up one factor of *any* proposed factorization. -/
theorem consume (h : R x y ≠ 0) (hf : Factors R n) :
    0 < n ∧ Factors (residual R x y) (n - 1) := by
  obtain ⟨s, a, b, rfl, repr⟩ := hf
  have hn := h
  rw [repr] at hn
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hb : b k y ≠ 0 := right_ne_zero_of_mul hne
  let A (i : ℕ) (u : U) := a i u - R u y / R x y * a i x
  have expand (u : U) (v : V) : residual R x y u v = ∑ i ∈ s, A i u * b i v := by
    simp only [A, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← repr]
    unfold residual
    ring
  let B (i : ℕ) (v : V) := b i v - b i y * (b k v / b k y)
  refine ⟨Finset.card_pos.mpr ⟨k, hk⟩, s.erase k, A, B, Finset.card_erase_of_mem hk, ?_⟩
  intro u v
  have hz : B k v = 0 := by unfold B; field_simp; ring
  calc
    residual R x y u v = ∑ i ∈ s, A i u * B i v := by
      simp only [B, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← expand, (pivot_zero h).1 u, zero_mul, sub_zero]
    _ = _ := by
      rw [← Finset.add_sum_erase s (fun i => A i u * B i v) hk]
      simp [hz]

/-- The list records the chosen suffixes in chronological order. -/
inductive Trace : (U → V → ℚ) → List V → (U → V → ℚ) → Prop
  | stop (R : U → V → ℚ) : Trace R [] R
  | pivot {R Q : U → V → ℚ} {x : U} {y : V} {ps : List V} :
    R x y ≠ 0 → Trace (residual R x y) ps Q → Trace R (y :: ps) Q

theorem Trace.zero (t : Trace R ps Q) (v : V)
    (h : v ∈ ps ∨ ∀ u, R u v = 0) : ∀ u, Q u v = 0 := by
  induction t with
  | stop => exact h.resolve_left (by simp)
  | @pivot R Q x y ps hn _ ih =>
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | mem
      · exact .inr (pivot_zero hn).1
      · exact .inl mem
    · exact .inr ((zeros_persist (u := x)).1 h)

/-- Row elimination preserves each linear dependence between columns. -/
theorem Trace.relation {s : Finset ℕ} {z : ℕ → V} {c : ℕ → ℚ}
    (t : Trace R ps Q) (h : ∀ u, R u y = ∑ i ∈ s, R u (z i) * c i) :
    ∀ u, Q u y = ∑ i ∈ s, Q u (z i) * c i := by
  induction t with
  | stop => exact h
  | @pivot R _ x v _ _ _ ih =>
    apply ih
    intro u
    have expand (w) : residual R x v u w = R u w - R u v / R x v * R x w := by
      unfold residual
      ring
    simp only [expand, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h u, h x]

/-- Even before termination, a new counterexample certifies an independent
    column of the original table, not just a distinct label. -/
theorem Trace.new_direction (t : Trace R ps Q) (hn : Q x y ≠ 0)
    (s : Finset ℕ) (z : ℕ → V) (c : ℕ → ℚ) (sel : ∀ i ∈ s, z i ∈ ps) :
    ¬ ∀ u, R u y = ∑ i ∈ s, R u (z i) * c i := by
  intro h
  apply hn
  rw [t.relation h x]
  exact Finset.sum_eq_zero fun i hi => by rw [t.zero (z i) (.inl (sel i hi)) x, zero_mul]

theorem Trace.lower (t : Trace R ps Q) (hf : Factors R n) : ps.length ≤ n := by
  induction t generalizing n with
  | stop => simp
  | pivot h _ ih =>
    obtain ⟨pos, hf'⟩ := consume h hf
    have := ih hf'
    simp only [List.length_cons]
    omega

/-- At equality an independently proved global upper bound certifies that
    the residual is zero everywhere, even off the sampled rows. -/
theorem Trace.saturated (t : Trace R ps Q) (hf : Factors R ps.length) : Q = 0 := by
  induction t with
  | stop =>
    obtain ⟨s, a, b, sz, repr⟩ := hf
    funext u v
    simp [repr u v, Finset.card_eq_zero.mp sz]
  | pivot h _ ih => exact ih (consume h hf).2

/-- The stopping test here is global. It does not follow from a finite table. -/
theorem finite_terminates (hf : Factors R n) : ∃ ps, Trace R ps 0 := by
  induction n generalizing R with
  | zero =>
    have hz := (Trace.stop R).saturated hf
    rw [hz]
    exact ⟨[], .stop 0⟩
  | succ n ih =>
    by_cases hz : ∀ u v, R u v = 0
    · have he : R = 0 := funext fun u => funext (hz u)
      rw [he]
      exact ⟨[], .stop 0⟩
    push Not at hz
    obtain ⟨u, v, h⟩ := hz
    obtain ⟨ps, run⟩ := ih (consume h hf).2
    exact ⟨v :: ps, .pivot h run⟩

/-- Undoing a trace recovers all columns from the original selected columns. -/
theorem Trace.cover [Inhabited V] (t : Trace R ps 0) :
    ∃ (s : Finset ℕ) (z : ℕ → V) (b : ℕ → V → ℚ),
      s.card = ps.length ∧ (∀ i ∈ s, z i ∈ ps) ∧ Covered R s z b := by
  generalize h0 : (0 : U → V → ℚ) = Q at t
  induction t with
  | stop => subst_vars; exact ⟨∅, fun _ => default, fun _ _ => 0, rfl, by simp, by simp [Covered]⟩
  | @pivot R _ x y ps _ _ ih =>
    obtain ⟨s, z, b, sz, sel, cover⟩ := ih h0
    obtain ⟨k, fresh⟩ := Finset.exists_notMem s
    let c (v : V) := R x v / R x y - ∑ i ∈ s, (R x (z i) / R x y) * b i v
    refine ⟨insert k s, fun i => if i = k then y else z i,
      fun i => if i = k then c else b i, by simp [fresh, sz], ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · have hne : i ≠ k := by rintro rfl; contradiction
        simp [hne, sel i hi]
    intro u v
    rw [Finset.sum_insert fresh]
    simp only [ite_true]
    have old := cover u v
    have reg (w : V) : residual R x y u w = R u w - R u y * (R x w / R x y) := by
      unfold residual
      ring
    simp only [reg, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at old
    have keep :
        (∑ i ∈ s, R u (if i = k then y else z i) * (if i = k then c else b i) v) =
        ∑ i ∈ s, R u (z i) * b i v := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hne : i ≠ k := by rintro rfl; contradiction
      simp [hne]
    rw [keep, sub_eq_iff_eq_add.mp old]
    unfold c
    ring

theorem Trace.exact_size [Inhabited V] (t : Trace R ps 0) :
    Factors R ps.length ∧ ∀ m, Factors R m → ps.length ≤ m := by
  obtain ⟨s, z, b, card, _, cov⟩ := t.cover
  exact ⟨⟨s, fun i u => R u (z i), b, card, cov⟩, fun _ h => t.lower h⟩

end Discovery

section Update

variable {α : Type} (F : List α → ℚ) (s : Finset ℕ) (v : ℕ → List α) (b : ℕ → List α → ℚ)

def cross (u w : List α) := F (u ++ w) - F u - F w

def summary (u : List α) : ℚ × (↥s → ℚ) :=
  (F u, fun i => cross F u (v i))

def reconstruct (z : ↥s → ℚ) (w : List α) : ℚ :=
  ∑ i ∈ s.attach, z i * b i w

/-- The transition only needs the coefficients for [a] and a :: v i. -/
def advance (state : ℚ × (↥s → ℚ)) (a : α) : ℚ × (↥s → ℚ) :=
  let d := reconstruct s b state.2
  (state.1 + F [a] + d [a], fun i => d (a :: v i) - d [a] + cross F [a] (v i))

variable {F s v b}

theorem reconstruct_exact (h : Covered (cross F) s v b) (u w : List α) :
    reconstruct s b (summary F s v u).2 w = cross F u w := by
  unfold reconstruct summary
  exact (Finset.sum_attach s (fun i => cross F u (v i) * b i w)).trans (h u w).symm

theorem advance_exact (h : Covered (cross F) s v b) (u : List α) (a : α) :
    advance F s v b (summary F s v u) a = summary F s v (u ++ [a]) := by
  unfold advance
  simp only [reconstruct_exact h]
  refine Prod.ext ?_ ?_
  · simp only [summary, cross]
    ring
  · funext i
    simp only [summary, cross, List.append_assoc, List.singleton_append]
    ring

theorem continue_exact (h : Covered (cross F) s v b) (u w : List α) :
    w.foldl (advance F s v b) (summary F s v u) = summary F s v (u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih => rw [List.foldl_cons, advance_exact h, ih]; simp

theorem future_iff (h : Covered (cross F) s v b) (u u' : List α) :
    summary F s v u = summary F s v u' ↔ ∀ w, F (u ++ w) = F (u' ++ w) := by
  constructor
  · intro eq w
    exact congrArg Prod.fst <| calc
      summary F s v (u ++ w) = _ := (continue_exact h u w).symm
      _ = _ := congrArg (w.foldl (advance F s v b)) eq
      _ = summary F s v (u' ++ w) := continue_exact h u' w
  · intro eq
    have head : F u = F u' := by simpa using eq []
    refine Prod.ext head ?_
    funext i
    simp only [summary, cross, head, eq]

/-- A globally finished elimination gives a reusable update on the actual
    chosen suffixes. No bound on the length of the continuation is required. -/
theorem Trace.realize {ps : List (List α)} (t : Trace (cross F) ps 0) :
    ∃ (s : Finset ℕ) (v : ℕ → List α) (b : ℕ → List α → ℚ),
      s.card = ps.length ∧ (∀ i ∈ s, v i ∈ ps) ∧
      (∀ u w, w.foldl (advance F s v b) (summary F s v u) = summary F s v (u ++ w)) ∧
      (∀ u u', summary F s v u = summary F s v u' ↔ ∀ w, F (u ++ w) = F (u' ++ w)) := by
  obtain ⟨s, z, b, card, sel, cov⟩ := t.cover
  exact ⟨s, z, b, card, sel, continue_exact cov, future_iff cov⟩

end Update

namespace Bits

/-- Zero cross terms on any bounded sample do not certify global closure. -/
theorem finite_sample_gap (n : ℕ) : ∃ F : List Bool → ℚ,
    (∀ u v : List Bool, u.length ≤ n → v.length ≤ n → cross F u v = 0) ∧
    (∃ u v, cross F u v ≠ 0) := by
  refine ⟨fun w => if w.length > 2 * n + 1 then 1 else 0, ?_, ?_⟩
  · intro u v hu hv
    simp [cross, show ¬u.length + v.length > 2 * n + 1 by omega,
      show ¬u.length > 2 * n + 1 by omega, show ¬v.length > 2 * n + 1 by omega]
  · refine ⟨List.replicate (2 * n + 1) false, [true], ?_⟩
    simp [cross, show ¬1 > 2 * n + 1 by omega]

/-- Count increasing embeddings. On the first input bit, skip it or (if it
    matches) use it as the first chosen position. -/
def count : List Bool → List Bool → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | p :: ps, a :: u => count (p :: ps) u + if p = a then count ps u else 0

/-- Each choice of positions contributes separately, even on repeated bits. -/
theorem count_spec (p u : List Bool) : count p u = u.sublists.count p := by
  induction u generalizing p with
  | nil => cases p <;> simp [count]
  | cons a u ih =>
    rw [(List.sublists_cons_perm_append a u).count_eq, List.count_append, ← ih]
    cases p with
    | nil => simp [count, List.count_eq_zero_of_not_mem, List.mem_map]
    | cons p ps =>
      rw [count]
      by_cases h : p = a
      · subst p
        rw [ite_eq_left rfl, List.count_map_of_injective _ _ List.cons_injective, ih ps]
      · rw [ite_eq_right h, List.count_eq_zero_of_not_mem]
        simp [List.mem_map, Ne.symm h]

theorem count_snoc (p u : List Bool) (x a : Bool) :
    count (p ++ [x]) (u ++ [a]) =
      count (p ++ [x]) u + if x = a then count p u else 0 := by
  induction u generalizing p with
  | nil =>
    cases p with
    | nil => simp [count]
    | cons _ tail => cases tail <;> simp [count]
  | cons c u ih =>
    cases p with
    | nil => specialize ih []; simp [count] at ih ⊢; omega
    | cons d p =>
      simp only [List.cons_append, count]
      rw [← List.cons_append, ih (d :: p), ih p]
      by_cases ha : x = a <;> by_cases hc : d = c <;> simp [ha, hc]
      omega

def N (p u : List Bool) : ℚ := count p u

theorem N_snoc (p u : List Bool) (x a : Bool) :
    N (p ++ [x]) (u ++ [a]) = N (p ++ [x]) u + if x = a then N p u else 0 := by
  unfold N
  rw [count_snoc]
  split <;> simp

abbrev Z := N [false]
abbrev P := N [false, true]
abbrev F := N [false, true, false]
abbrev G := N [false, true, true]
abbrev ones := N [true]
abbrev pairs := N [true, false]
abbrev ones2 := N [true, true]

theorem Z_step (u : List Bool) (a : Bool) :
    Z (u ++ [a]) = Z u + if false = a then 1 else 0 := by
  have h : N [] u = 1 := by simp [N, count]
  simpa only [Z, List.nil_append, h] using N_snoc [] u false a

theorem ones_step (u : List Bool) (a : Bool) :
    ones (u ++ [a]) = ones u + if true = a then 1 else 0 := by
  have h : N [] u = 1 := by simp [N, count]
  simpa only [ones, List.nil_append, h] using N_snoc [] u true a

theorem P_step (u : List Bool) (a : Bool) :
    P (u ++ [a]) = P u + if true = a then Z u else 0 := N_snoc [false] u true a

theorem F_step (u : List Bool) (a : Bool) :
    F (u ++ [a]) = F u + if false = a then P u else 0 := N_snoc [false, true] u false a

theorem G_step (u : List Bool) (a : Bool) :
    G (u ++ [a]) = G u + if true = a then P u else 0 := N_snoc [false, true] u true a

theorem pairs_step (u : List Bool) (a : Bool) :
    pairs (u ++ [a]) = pairs u + if false = a then ones u else 0 := N_snoc [true] u false a

theorem ones2_step (u : List Bool) (a : Bool) :
    ones2 (u ++ [a]) = ones2 u + if true = a then ones u else 0 := N_snoc [true] u true a

theorem Z_append (u v : List Bool) : Z (u ++ v) = Z u + Z v := by
  induction v using List.reverseRecOn with
  | nil => simp [Z, N, count]
  | append_singleton v a ih =>
    rw [← List.append_assoc, Z_step, Z_step, ih, add_assoc]

theorem P_append (u v : List Bool) : P (u ++ v) = P u + P v + Z u * ones v := by
  induction v using List.reverseRecOn with
  | nil => simp [P, ones, N, count]
  | append_singleton v a ih =>
    rw [← List.append_assoc, P_step, P_step, ih, Z_append, ones_step]
    split <;> ring

theorem F_factor (u v : List Bool) : cross F u v = P u * Z v + Z u * pairs v := by
  induction v using List.reverseRecOn with
  | nil => simp [cross, F, Z, pairs, N, count]
  | append_singleton v a ih =>
    unfold cross at *
    rw [← List.append_assoc, F_step, F_step, P_append, Z_step, pairs_step]
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp ih)]
    split <;> ring

theorem G_factor (u v : List Bool) : cross G u v = P u * ones v + Z u * ones2 v := by
  induction v using List.reverseRecOn with
  | nil => simp [cross, G, ones, ones2, N, count]
  | append_singleton v a ih =>
    unfold cross at *
    rw [← List.append_assoc, G_step, G_step, P_append, ones_step, ones2_step]
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp ih)]
    split <;> ring

/-- Two suffixes recover the observations used by the decomposition. -/
theorem zero_column (u : List Bool) : cross F u [false] = P u := by
  simp [F_factor, Z, pairs, N, count]

theorem ten_column (u : List Bool) : cross F u [true, false] = P u + Z u := by
  simp [F_factor, Z, pairs, N, count]

private abbrev firstResidual := residual (cross F) [false] [true, false]

theorem first_residual (u v : List Bool) :
    firstResidual u v = P u * (Z v - pairs v) := by
  unfold firstResidual residual
  rw [ten_column, ten_column, F_factor, F_factor]
  simp [P, Z, N, count]
  ring

theorem two_pivots : Trace (cross F) [[true, false], [false]] 0 := by
  have h₁ : cross F [false] [true, false] ≠ 0 := by
    simp [ten_column, P, Z, N, count]
  have h₂ : firstResidual [false, true] [false] ≠ 0 := by
    simp [first_residual, P, Z, pairs, N, count]
  have done : residual firstResidual [false, true] [false] = 0 := by
    funext u v
    unfold residual
    simp [first_residual, P, Z, pairs, N, count]
  refine .pivot h₁ (.pivot h₂ ?_)
  rw [done]
  exact .stop 0

theorem two_products_exact : Factors (cross F) 2 ∧ ∀ m, Factors (cross F) m → 2 ≤ m :=
  two_pivots.exact_size

def record (u : List Bool) := (Z u, P u, F u)

def step (s : ℚ × ℚ × ℚ) : Bool → ℚ × ℚ × ℚ
  | false => (s.1 + 1, s.2.1, s.2.2 + s.2.1)
  | true => (s.1, s.2.1 + s.1, s.2.2)

theorem step_exact (u : List Bool) (a : Bool) :
    step (record u) a = record (u ++ [a]) := by
  cases a <;> simp [record, step, Z_step, P_step, F_step]

theorem algorithm (u : List Bool) : u.foldl step (0, 0, 0) = record u := by
  induction u using List.reverseRecOn with
  | nil => simp [record, Z, P, F, N, count]
  | append_singleton u a ih => simp [List.foldl_append, ih, step_exact]

theorem record_exact (u w : List Bool) :
    record u = record w ↔ ∀ v, F (u ++ v) = F (w ++ v) := by
  constructor
  · intro eq v
    simp only [record, Prod.mk.injEq] at eq
    have val (r : List Bool) :=
      sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (F_factor r v))
    rw [val u, val w, eq.1, eq.2.1, eq.2.2]
  · intro h
    have hf : F u = F w := by simpa using h []
    have hc (v) : cross F u v = cross F w v := by simp only [cross, h, hf]
    have hp : P u = P w := by simpa only [zero_column] using hc [false]
    have hz : Z u = Z w := by simpa only [ten_column, hp, add_right_inj] using hc [true, false]
    simp only [record, hf, hp, hz]

theorem new_increment (u w : List Bool) (eq : record u = record w) (v : List Bool) :
    G (u ++ v) - G u = G (w ++ v) - G w := by
  simp only [record, Prod.mk.injEq] at eq
  have val (r) := sub_eq_iff_eq_add.mp (G_factor r v)
  rw [val u, val w, eq.1, eq.2.1]

def left := [true, false, true, false, true, true, true, false]
def right := [false, true, true, true, true, false, false, true]

theorem lost_history :
    left.length = right.length ∧ record left = (3, 7, 8) ∧ record right = (3, 7, 8) ∧
    G left = 9 ∧ G right = 10 := by
  decide +kernel

theorem no_recovery : ¬ ∃ g : ℕ → ℚ × ℚ × ℚ → ℚ, ∀ w, g (List.length w) (record w) = G w := by
  rintro ⟨g, hg⟩
  obtain ⟨hlen, hl, hr, hgl, hgr⟩ := lost_history
  have h := hg left
  rw [hlen, hl, ← hr, hg right, hgl, hgr] at h
  exact (by decide : (10 : ℚ) ≠ 9) h

end Bits

/-! A discovery changes the remaining question. A completed answer gives
an exact summary for a prescribed family of future observations. -/
section
variable {U V : Type} {R : U → V → ℚ} {x : U} {y : V}

/-- The unfinished job is a representation of the residual. Prepending the
new observation reconstructs a trace to which Trace.cover applies. -/
def pivotRefinement (h : R x y ≠ 0) :
    Refinement (fun ps => Trace R ps 0) (fun qs => Trace (residual R x y) qs 0) where
  build := List.cons y
  sound _ t := .pivot h t

open Discovery

/-- Each observed pivot contributes one conditional link. Even an unfinished
trace can be handed over. Any later solution of the last residual plugs in. -/
theorem Trace.install {ps : List V} {T : U → V → ℚ} (t : Trace R ps T) :
    ∃ N : List Link, N.length = ps.length ∧ (∀ e ∈ N, ¬Subsingleton e.Y) ∧
      ∀ M, N ⊆ M → ∀ qs, Offers M (fun s => Trace T s 0) qs →
        Offers M (fun s => Trace R s 0) (ps ++ qs) := by
  induction t with
  | stop => exact ⟨[], rfl, by simp, fun _ _ _ h => h⟩
  | @pivot R T x y ps h _ ih =>
    obtain ⟨N, size, blocked, resume⟩ := ih
    refine ⟨link (pivotRefinement h) :: N, by simp [size], ?_, ?_⟩
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | old
      · intro ss
        exact List.cons_ne_nil y [] (ss.elim [y] [])
      · exact blocked e old
    · intro M sub qs sol
      exact .apply (pivotRefinement h) (sub (by simp))
        (resume M (fun _ h => sub (List.mem_cons_of_mem _ h)) qs sol)

/-- In the 010 problem two dormant steps offer no complete trace. Adding only
the empty decomposition of the zero residual activates both. -/
theorem Bits.activation :
    let goal := fun ps => Trace (cross Bits.F) ps 0
    let done := fun ps => Trace (0 : List Bool → List Bool → ℚ) ps 0
    ∃ N : List Link, N.length = 2 ∧ (∀ ps, ¬Offers N goal ps) ∧
      Offers (link (fact (P := done) [] (.stop 0)) :: N) goal [[true,false],[false]] := by
  intro goal done
  obtain ⟨N, size, blocked, resume⟩ := Bits.two_pivots.install
  refine ⟨N, size, fun _ h => ?_, ?_⟩
  · exact List.cons_ne_nil [] [] ((h.unseeded blocked).elim [[]] [])
  · exact resume _ (List.subset_cons_of_subset _ (List.Subset.refl _)) []
      (.apply (fact (P := done) [] (.stop 0)) (by simp) .unit)

/-- Choosing any nonzero entry preserves feasibility at a given column
budget, charging exactly one column for the new observation. -/
theorem pivot_budget_iff (h : R x y ≠ 0) (n : ℕ) :
    (∃ ps, Trace R ps 0 ∧ ps.length ≤ n + 1) ↔
    ∃ qs, Trace (residual R x y) qs 0 ∧ qs.length ≤ n := by
  constructor
  · rintro ⟨ps, t, bound⟩
    let _ : Inhabited V := ⟨y⟩
    have hf := (consume h t.exact_size.1).2
    obtain ⟨qs, tq⟩ := finite_terminates hf
    exact ⟨qs, tq, (tq.lower hf).trans (by omega)⟩
  · rintro ⟨qs, t, bound⟩
    exact ⟨_, (pivotRefinement h).sound qs t, Nat.succ_le_succ bound⟩

/-- This same step loses answers if the first observation itself matters. -/
theorem pivot_not_exact {x' : U} {y' : V} {n : ℕ}
    (h : R x y ≠ 0) (other : R x' y' ≠ 0) (ne : y' ≠ y) (hf : Factors R n) :
    ¬ (pivotRefinement h).Exact := by
  obtain ⟨qs, t⟩ := finite_terminates (consume other hf).2
  intro exactStep
  obtain ⟨_, _, e⟩ := exactStep _ (.pivot other t)
  exact ne (List.cons.inj e).1.symm
end

section
variable {α : Type} {F : List α → ℚ}

def stream (F : List α → ℚ) : History.System (List α) α ℚ :=
  ⟨fun u a => u ++ [a], F⟩

theorem stream_same (u v : List α) :
    (stream F).Same u v ↔ ∀ w, F (u ++ w) = F (v ++ w) := by
  have run (s w : List α) : (stream F).run s w = s ++ w := by
    induction w generalizing s with
    | nil => simp [History.System.run]
    | cons a w ih =>
      change (stream F).run (s ++ [a]) w = _
      rw [ih, List.append_assoc]
      rfl
  rw [History.System.Same, funext_iff]
  simp only [History.System.profile, run]
  rfl

/-- At global closure, every closed summary for arbitrary string extensions
must distinguish all histories distinguished by the discovered columns. -/
theorem Trace.coarsest {ps : List (List α)} (t : Trace (cross F) ps 0) :
    ∃ (s : Finset ℕ) (v : ℕ → List α),
      s.card = ps.length ∧ (∀ i ∈ s, v i ∈ ps) ∧
      (stream F).Closed (summary F s v) ∧
      ∀ {Z : Type} (π : List α → Z), (stream F).Closed π →
        History.Depends π (summary F s v) := by
  obtain ⟨s, v, b, card, sel, cov⟩ := t.cover
  refine ⟨s, v, card, sel, ⟨fun _ _ e => congrArg Prod.fst e, ?_⟩, ?_⟩
  · intro a u w e
    exact (advance_exact cov u a).symm.trans
      ((congrArg (fun z => advance F s v b z a) e).trans (advance_exact cov w a))
  · intro Z π closed u w e
    exact (future_iff cov u w).mpr ((stream_same u w).mp ((stream F).coarsest.2 π closed e))
end

namespace Bits

/-! Start with the question alone. At each step, which next letter can
possibly split a currently indistinguishable pair of histories? -/
def separates {Y : Type} (π : List Bool → Y) (a : Bool) :=
  ∃ u w, π u = π w ∧ (stream F).refineAt π a u ≠ (stream F).refineAt π a w

theorem first_letter (a : Bool) : separates F a ↔ a = false := by
  constructor
  · rintro ⟨u,w,same,diff⟩
    cases a with
    | false => rfl
    | true => exact (diff (by simp [History.System.refineAt, stream, F_step, same])).elim
  · rintro rfl
    exact ⟨[], [false,true], by decide +kernel⟩

def afterZero := (stream F).refineAt F false

theorem next_letter (a : Bool) : separates afterZero a ↔ a = true := by
  constructor
  · rintro ⟨u,w,same,diff⟩
    cases a with
    | true => rfl
    | false =>
      have eq : F u = F w ∧ P u = P w := by
        simp [afterZero, History.System.refineAt, stream, F_step] at same
        exact ⟨same.1, add_left_cancel (same.1 ▸ same.2 : F w + P u = F w + P w)⟩
      exfalso
      apply diff
      simp only [afterZero, History.System.refineAt, stream, F_step, P_step, eq.1, eq.2]
      simp
  · rintro rfl
    exact ⟨[], [false], by decide +kernel⟩

def grown := (stream F).refineAt afterZero true

/-- Both choices are forced. The resulting distinction agrees with the
one obtained independently by decomposing the entire cross table. -/
theorem grown_iff (u w : List Bool) : grown u = grown w ↔ record u = record w := by
  simp only [grown, afterZero, History.System.refineAt, stream, record, F_step, P_step,
    Prod.mk.injEq]
  simp
  constructor
  · rintro ⟨⟨f,p⟩,_,z⟩
    rw [f] at p z
    have hp := add_left_cancel p
    rw [hp] at z
    exact ⟨add_left_cancel (add_left_cancel z),hp,f⟩
  · rintro ⟨z,p,f⟩
    simp [f,p,z]

theorem grown_closed : (stream F).Closed grown := by
  constructor
  · intro u w eq
    exact congrArg (fun x => x.2.2) ((grown_iff u w).mp eq)
  · intro a u w eq
    apply (grown_iff _ _).mpr
    exact (step_exact u a).symm.trans
      ((congrArg (fun s => step s a) ((grown_iff u w).mp eq)).trans (step_exact w a))

end Bits
end Horos.Series
