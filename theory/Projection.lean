import History
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-! On a finite set of histories, averaging by summary gives the orthogonal
projection onto summary-dependent real observations. Only inhabited summary
values contribute to the dimension. -/

noncomputable section
open scoped Classical
namespace Horos.Projection

variable {H Z : Type} [Fintype H] (π : H → Z)

private def fiber (z : Z) : Finset H := Finset.univ.filter fun k => π k = z

/-- Arithmetic mean on the class of the given history. -/
def avg (f : H → ℝ) (h : H) : ℝ :=
  ((fiber π (π h)).card : ℝ)⁻¹ * ∑ k ∈ fiber π (π h), f k

theorem avg_depends (f : H → ℝ) : Horos.History.Depends π (avg π f) := by
  intro h k e
  unfold avg
  rw [e]

theorem avg_eq_iff (f : H → ℝ) : avg π f = f ↔ Horos.History.Depends π f := by
  constructor
  · intro eq
    exact eq ▸ avg_depends π f
  intro hf
  funext h
  have hs : (∑ k ∈ fiber π (π h), f k) = ∑ _k ∈ fiber π (π h), f h :=
    Finset.sum_congr rfl fun _ hk => hf (Finset.mem_filter.mp hk).2
  have hc : ((fiber π (π h)).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨h, by simp [fiber]⟩
  rw [avg, hs, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

/-- Each row distributes mass uniformly over a single nonempty class. -/
def proj : Matrix H H ℝ :=
  Matrix.of fun h k => if π k = π h then ((fiber π (π h)).card : ℝ)⁻¹ else 0

theorem proj_mulVec (f : H → ℝ) : (proj π).mulVec f = avg π f := by
  funext h
  simp [Matrix.mulVec, dotProduct, proj, avg, fiber, Finset.mul_sum, Finset.sum_filter, ite_mul]

theorem proj_transpose : (proj π).transpose = proj π := by
  ext h k
  by_cases he : π h = π k
  · simp [proj, he]
  simp [proj, he, Ne.symm he]

-- Factor through the occupied classes. The two maps are inverse on class
-- observations, even when π has no values at all.
private def spread : Matrix H (Set.range π) ℝ :=
  Matrix.of fun h z => if Set.rangeFactorization π h = z then 1 else 0

private def collect : Matrix (Set.range π) H ℝ :=
  Matrix.of fun z k => if π k = z.val then ((fiber π z.val).card : ℝ)⁻¹ else 0

private theorem spread_collect [Fintype (Set.range π)] :
    spread π * collect π = proj π := by
  ext h k
  simp [Matrix.mul_apply, spread, ite_mul]
  by_cases e : π k = π h <;> simp [collect, proj, e]

private theorem collect_spread :
    collect π * spread π = 1 := by
  ext z w
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : z = w
  · subst w
    obtain ⟨k,hk⟩ := z.property
    have hc : ((fiber π z.val).card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr ⟨k, by simp [fiber, hk]⟩
    simp only [collect, spread, Matrix.of_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    change (∑ i ∈ fiber π z.val, _) = 1
    have hi : ∀ i ∈ fiber π z.val, Set.rangeFactorization π i = z :=
      fun _ hm => Subtype.ext (Finset.mem_filter.mp hm).2
    rw [Finset.sum_congr rfl (fun i hm => by rw [ite_eq_left (hi i hm), mul_one]),
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : Set.rangeFactorization π i = w
  · have hn : π i ≠ z.val := fun e => h ((Subtype.ext e).symm.trans he)
    simp [collect, hn]
  simp [spread, he]

theorem proj_idempotent : proj π * proj π = proj π := by
  let := Fintype.ofFinite (Set.range π)
  rw [← spread_collect, Matrix.mul_assoc, ← Matrix.mul_assoc (collect π),
    collect_spread, Matrix.one_mul]

theorem proj_trace : (proj π).trace = (Nat.card (Set.range π) : ℝ) := by
  let := Fintype.ofFinite (Set.range π)
  rw [← spread_collect, Matrix.trace_mul_comm, collect_spread, Matrix.trace_one,
    Nat.card_eq_fintype_card]

theorem proj_rank : (proj π).rank = Nat.card (Set.range π) := by
  let := Fintype.ofFinite (Set.range π)
  rw [← spread_collect, Nat.card_eq_fintype_card]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (spread π).rank_le_card_width
  calc
    _ = (collect π * spread π).rank := by rw [collect_spread, Matrix.rank_one]
    _ ≤ (spread π).rank := Matrix.rank_mul_le_right _ _
    _ = (spread π * collect π * spread π).rank := by
      rw [Matrix.mul_assoc, collect_spread, Matrix.mul_one]
    _ ≤ _ := Matrix.rank_mul_le_left _ _

end Horos.Projection
