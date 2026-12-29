import Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Splitting a nonempty class adds one direction to its averaging operator.
The error reduction concerns a specified real observation on a finite sample. -/

namespace Horos.Split

noncomputable section

variable {H : Type} [DecidableEq H] {A B C D : Finset H}

def flag (A : Finset H) (x : H) : ℝ := if x ∈ A then 1 else 0

def block (A : Finset H) : Matrix H H ℝ :=
  Matrix.of fun i j => flag A i * flag A j / A.card

def contrast (A B : Finset H) (i : H) : ℝ :=
  flag A i / A.card - flag B i / B.card

def weight (A B : Finset H) : ℝ :=
  (A.card : ℝ) * B.card / (A.card + (B.card : ℝ))

omit [DecidableEq H] in
private lemma card_pos (hA : A.Nonempty) : 0 < (A.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr hA

omit [DecidableEq H] in
theorem weight_pos (hA : A.Nonempty) (hB : B.Nonempty) : 0 < weight A B := by
  have := card_pos hA
  have := card_pos hB
  unfold weight
  positivity

lemma flag_union (hd : Disjoint A B) (i : H) :
    flag (A ∪ B) i = flag A i + flag B i := by
  by_cases h : i ∈ A
  · simp [flag, h, Finset.disjoint_left.mp hd h]
  · simp [flag, h]

/-- The non-unit contrast avoids square roots. Its outer product has coefficient
equal to the one in the error reduction formula below. -/
theorem split_eq (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    block A + block B - block (A ∪ B) =
      weight A B • Matrix.vecMulVec (contrast A B) (contrast A B) := by
  have ha := card_pos hA
  have hb := card_pos hB
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, block, Matrix.of_apply, contrast, weight, flag_union hd,
    Finset.card_union_of_disjoint hd, Nat.cast_add]
  field_simp
  ring

def mean (A : Finset H) (f : H → ℝ) : ℝ := (∑ i ∈ A, f i) / A.card

def error (A : Finset H) (f : H → ℝ) : ℝ := ∑ i ∈ A, (f i - mean A f) ^ 2

omit [DecidableEq H] in
private lemma error_eq (hA : A.Nonempty) (f : H → ℝ) :
    error A f = (∑ i ∈ A, f i ^ 2) - (∑ i ∈ A, f i) ^ 2 / A.card := by
  have ha := card_pos hA
  simp only [error, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mean]
  field_simp
  ring

/-- Exact drop in total squared prediction error on one split. -/
theorem error_drop (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (f : H → ℝ) :
    error (A ∪ B) f - (error A f + error B f) =
      weight A B * (mean A f - mean B f) ^ 2 := by
  have ha := card_pos hA
  have hb := card_pos hB
  rw [error_eq (hA.mono Finset.subset_union_left), error_eq hA, error_eq hB]
  simp only [weight, mean, Finset.card_union_of_disjoint hd, Nat.cast_add, Finset.sum_union hd]
  field_simp
  ring

theorem strict_improvement (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (f : H → ℝ) :
    error A f + error B f < error (A ∪ B) f ↔ mean A f ≠ mean B f := by
  rw [← sub_pos, error_drop hA hB hd, mul_pos_iff_of_pos_left (weight_pos hA hB),
    sq_pos_iff, sub_ne_zero]

variable [Fintype H]

private lemma sum_flag (A : Finset H) (f : H → ℝ) :
    ∑ i, flag A i * f i = ∑ i ∈ A, f i := by
  simp [flag, ite_mul, Finset.sum_ite_mem]

theorem block_apply (A : Finset H) (f : H → ℝ) (i : H) :
    (block A).mulVec f i = flag A i * mean A f := by
  simp only [Matrix.mulVec, dotProduct, block, Matrix.of_apply, mean]
  rw [← sum_flag A f, div_eq_mul_inv (∑ _, _), ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma trace_block (hA : A.Nonempty) : (block A).trace = 1 := by
  have ha := card_pos hA
  simp only [Matrix.trace, Matrix.diag_apply, block, Matrix.of_apply]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_flag]
  rw [← div_eq_mul_inv]
  have e : ∑ i ∈ A, flag A i = (A.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => by simp [flag, hi])]
    simp
  rw [e, div_self ha.ne']

lemma rank_trace (P : Matrix H H ℝ) (hp : P * P = P) :
    (P.rank : ℝ) = P.trace := by
  have h : IsIdempotentElem P.toLin' := by
    show P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  rw [← P.trace_toLin'_eq, (LinearMap.isProj_range_iff_isIdempotentElem _).mpr h |>.trace]
  rfl

private lemma block_mul_of_subset (hA : A.Nonempty) (h : A ⊆ B) (i j : H) :
    (block A * block B) i j = flag A i * flag B j / B.card := by
  change (block A).mulVec (fun t => block B t j) i = _
  rw [block_apply]
  have hconst : ∀ t ∈ A, block B t j = flag B j / B.card :=
    fun t ht => by simp [block, flag, h ht]
  unfold mean
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (card_pos hA).ne', mul_div_assoc']

lemma block_idem (hA : A.Nonempty) : block A * block A = block A := by
  ext i j
  exact block_mul_of_subset hA (Finset.Subset.refl A) i j

lemma block_orthogonal (hd : Disjoint A B) : block A * block B = 0 := by
  ext i j
  change (block A).mulVec (fun t => block B t j) i = 0
  rw [block_apply]
  have hconst : ∀ t ∈ A, block B t j = 0 :=
    fun t ht => by simp [block, flag, Finset.disjoint_left.mp hd ht]
  simp [mean, Finset.sum_eq_zero hconst]

omit [Fintype H] in
private lemma symm_block (A : Finset H) : (block A).transpose = block A := by
  ext i j
  simp [block, mul_comm]

private lemma refinement (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    (block A + block B) * block (A ∪ B) = block (A ∪ B) := by
  rw [add_mul]
  ext i j
  rw [Matrix.add_apply, block_mul_of_subset hA Finset.subset_union_left,
    block_mul_of_subset hB Finset.subset_union_right]
  simp only [block, Matrix.of_apply, flag_union hd]
  ring

theorem split_idem (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    IsIdempotentElem (block A + block B - block (A ∪ B)) := by
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have h₁ := refinement hA hB hd
  have h₂ := congrArg Matrix.transpose h₁
  simp only [Matrix.transpose_mul, Matrix.transpose_add, symm_block] at h₂
  have he : (block A + block B) * (block A + block B) = block A + block B := by
    rw [add_mul, mul_add, mul_add, block_idem hA, block_idem hB,
      block_orthogonal hd, block_orthogonal hd.symm, add_zero, zero_add]
  unfold IsIdempotentElem
  rw [sub_mul, mul_sub, mul_sub, h₁, h₂, block_idem hU, he, sub_self, sub_zero]

theorem split_rank (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    (block A + block B - block (A ∪ B)).rank = 1 := by
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have tr := rank_trace _ (split_idem hA hB hd)
  rw [Matrix.trace_sub, Matrix.trace_add, trace_block hA, trace_block hB, trace_block hU,
    add_sub_cancel_right] at tr
  exact_mod_cast tr

omit [Fintype H] in
/-- For a fixed probe the gain from a split must pay for the loss from a merge. -/
theorem exchange_drop (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hD : D.Nonempty) (hab : Disjoint A B) (hcd : Disjoint C D) (f : H → ℝ) :
    (error A f + error B f + error (C ∪ D) f) -
      (error (A ∪ B) f + (error C f + error D f)) =
      weight C D * (mean C f - mean D f) ^ 2 - weight A B * (mean A f - mean B f) ^ 2 := by
  rw [← error_drop hA hB hab, ← error_drop hC hD hcd]
  ring

open scoped Classical
open Projection

variable {Z W : Type} (π : H → Z) (σ : H → W)

private def cell (h : H) : Finset H := Finset.univ.filter fun k => π k = π h

/-- Occupied classes as sets, independent of the names of summary values. -/
def classes : Finset (Finset H) := Finset.univ.image (cell π)

omit [DecidableEq H] in
private lemma own_cell (h : H) : h ∈ cell π h := by simp [cell]

private lemma cell_unique {h : H} (ha : A ∈ classes π) (hi : h ∈ A) :
    A = cell π h := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  have e := (Finset.mem_filter.mp hi).2
  unfold cell
  rw [e]

theorem proj_eq_blocks : proj π = ∑ E ∈ classes π, block E := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (cell π i)]
  · change (if π j = π i then ((cell π i).card : ℝ)⁻¹ else 0) = _
    by_cases h : π j = π i <;> simp [block, flag, cell, h]
  · intro E he h
    have hi : i ∉ E := fun hi => h (cell_unique π he hi)
    simp [block, flag, hi]
  · exact fun h => (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim

theorem rank_classes : (proj π).rank = (classes π).card := by
  have tr := rank_trace _ (proj_idempotent π)
  rw [proj_eq_blocks π, Matrix.trace_sum] at tr
  have e : ∀ E ∈ classes π, (block E).trace = 1 := by
    intro E he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact trace_block ⟨i, own_cell π i⟩
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← proj_eq_blocks π] at tr
  exact_mod_cast tr

/-- Rank is fixed exactly when equally many old and new blocks are exchanged.
The label types may differ and arbitrarily many classes may stay unchanged. -/
theorem exchange_rank :
    (proj π).rank = (proj σ).rank ↔
      (classes π \ classes σ).card = (classes σ \ classes π).card := by
  rw [rank_classes, rank_classes, Finset.card_sdiff_eq_card_sdiff_iff]

/-- Local block updates do not require recomputing the unchanged classes. -/
theorem proj_exchange :
    proj σ - proj π = (∑ E ∈ classes σ \ classes π, block E) -
      ∑ E ∈ classes π \ classes σ, block E := by
  rw [proj_eq_blocks, proj_eq_blocks, Finset.sum_sdiff_sub_sum_sdiff]

private lemma split_change {V : Type} [AddCommGroup V] (F : Finset H → V)
    (hA : A.Nonempty) (hd : Disjoint A B)
    (old : classes π \ classes σ = {A ∪ B}) (new : classes σ \ classes π = {A, B}) :
    (∑ E ∈ classes σ, F E) - (∑ E ∈ classes π, F E) = F A + F B - F (A ∪ B) := by
  have ne : A ≠ B := by
    intro e
    obtain ⟨i, hi⟩ := hA
    exact Finset.disjoint_left.mp hd hi (e ▸ hi)
  rw [← Finset.sum_sdiff_sub_sum_sdiff, old, new, Finset.sum_insert (by simpa using ne),
    Finset.sum_singleton, Finset.sum_singleton]

theorem proj_split (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (old : classes π \ classes σ = {A ∪ B}) (new : classes σ \ classes π = {A, B}) :
    proj σ - proj π = weight A B • Matrix.vecMulVec (contrast A B) (contrast A B) ∧
      (proj σ - proj π).rank = 1 := by
  rw [proj_eq_blocks, proj_eq_blocks, split_change π σ block hA hd old new]
  exact ⟨split_eq hA hB hd, split_rank hA hB hd⟩

/-- Relate the classwise errors to the global prediction. -/
theorem error_classes (f : H → ℝ) :
    (∑ h, (f h - avg π f h) ^ 2) = ∑ E ∈ classes π, error E f := by
  have eq : ∀ h, mean (cell π h) f = avg π f h := by
    intro h
    change _ = ((cell π h).card : ℝ)⁻¹ * ∑ i ∈ cell π h, f i
    rw [mean, div_eq_inv_mul]
  have ee : ∀ E, error E f = ∑ i, flag E i * (f i - mean E f) ^ 2 :=
    fun E => (sum_flag E _).symm
  simp_rw [ee]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (cell π i)]
  · simp [flag, own_cell π i, eq i]
  · intro E he h
    have hi : i ∉ E := fun hi => h (cell_unique π he hi)
    simp [flag, hi]
  · exact fun h => (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim

/-- Global reduction in squared error when precisely one class splits. -/
theorem proj_error_drop (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (old : classes π \ classes σ = {A ∪ B}) (new : classes σ \ classes π = {A, B})
    (f : H → ℝ) :
    (∑ i, (f i - avg π f i) ^ 2) - (∑ i, (f i - avg σ f i) ^ 2) =
      weight A B * (mean A f - mean B f) ^ 2 := by
  rw [error_classes, error_classes, ← neg_sub,
    split_change π σ (fun E => error E f) hA hd old new, neg_sub]
  exact error_drop hA hB hd f

end

end Horos.Split
