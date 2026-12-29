import Split
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Algebra of a continuous relaxation. The score is linear in the projector
with the observation matrix held fixed. These identities do not assert that a
flow exists or that a discrete step preserves the projector constraints. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace Horos.Relaxation

variable {H I : Type} [Fintype H] [Fintype I]
variable {P C V : Matrix H H ℝ}

/-- The component of the score matrix tangent to the projector constraint. -/
def G (P C : Matrix H H ℝ) : Matrix H H ℝ :=
  P * (P * C - C * P) - (P * C - C * P) * P

theorem G_transpose (hs : Pᵀ = P) (hc : Cᵀ = C) : (G P C)ᵀ = G P C := by
  simp only [G, Matrix.transpose_sub, Matrix.transpose_mul, hs, hc]
  rw [← neg_sub (P * C) (C * P), Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

theorem G_tangent (hp : P * P = P) (C : Matrix H H ℝ) :
    P * G P C + G P C * P = G P C := by
  unfold G
  generalize P * C - C * P = W
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P, hp,
    Matrix.mul_assoc W P P, hp, Matrix.mul_assoc P W P, sub_add_sub_cancel]

private theorem G_fixed (hp : P * P = P) (hv : P * V + V * P = V) : G P V = V := by
  have hz : P * (P * V + V * P) = P * V := congrArg (P * ·) hv
  rw [Matrix.mul_add, ← Matrix.mul_assoc P P, hp, add_eq_left] at hz
  rw [G, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P, hp,
    Matrix.mul_assoc V P P, hp, Matrix.mul_assoc P V P, hz, sub_zero, zero_sub,
    sub_neg_eq_add, hv]

private theorem trace_commutator (P X Y : Matrix H H ℝ) :
    ((P * X - X * P) * Y).trace = -(X * (P * Y - Y * P)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    neg_sub, Matrix.mul_assoc P X Y, Matrix.trace_mul_comm P (X * Y),
    Matrix.mul_assoc X Y P, Matrix.mul_assoc X P Y]

/-- The pairing agrees on every tangent direction. The linearized idempotence
condition suffices here, even without assuming symmetry of the direction. -/
theorem G_pairing (hp : P * P = P) (hs : Pᵀ = P) (hc : Cᵀ = C)
    (hv : P * V + V * P = V) : ((G P C)ᵀ * V).trace = (C * V).trace := by
  rw [G_transpose hs hc, G, trace_commutator, trace_commutator, neg_neg]
  exact congrArg (fun X => (C * X).trace) (G_fixed hp hv)

theorem frobenius_sq (F : Matrix H I ℝ) : ‖F‖ ^ 2 = (F * Fᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Matrix.trace, Matrix.mul_apply, pow_two]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

/-- First-order gain for the linear score P ↦ trace (P C). -/
theorem score_rate (hp : P * P = P) (hs : Pᵀ = P) (hc : Cᵀ = C) :
    (G P C * C).trace = ‖G P C‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, ← G_pairing hp hs hc (G_tangent hp C),
    frobenius_sq, Matrix.trace_mul_comm]

/-- The unexplained part of an observation panel for C = F Fᵀ. -/
theorem panel_error (hp : P * P = P) (hs : Pᵀ = P) (F : Matrix H I ℝ) :
    ‖F - P * F‖ ^ 2 = (F * Fᵀ).trace - (P * (F * Fᵀ)).trace := by
  have hz : P * (F - P * F) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hp, sub_self]
  rw [frobenius_sq, Matrix.transpose_sub, Matrix.transpose_mul, hs,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm (F - P * F) (Fᵀ * P),
    Matrix.mul_assoc Fᵀ P, hz, Matrix.mul_zero, Matrix.trace_zero, sub_zero,
    Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]

/-- On a fixed finite history set, a continuous family of exact class averages
on a connected time axis is constant, even if the label types change. The
tangent calculation above therefore cannot implement a nontrivial exact edit. -/
theorem continuous_exact_constant {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (p : T → Matrix H H ℝ) (cont : Continuous p)
    (exactClass : ∀ t, ∃ (Z : Type) (π : H → Z), p t = Projection.proj π)
    (s t : T) : p s = p t := by
  classical
  have fin : (Set.range p).Finite := by
    apply (Set.finite_range (fun C : Finset (Finset H) => ∑ E ∈ C, Split.block E)).subset
    rintro _ ⟨i,rfl⟩
    obtain ⟨_,π,e⟩ := exactClass i
    exact ⟨Split.classes π, (e.trans (Split.proj_eq_blocks π)).symm⟩
  by_contra ne
  exact fin.not_infinite ((isPreconnected_range cont).infinite_of_nontrivial
    ⟨p s, ⟨s,rfl⟩, p t, ⟨t,rfl⟩, ne⟩)

end Horos.Relaxation
