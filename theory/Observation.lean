import Projection

/-! On finite histories, constants and closure under pointwise arithmetic
force the entire observation family to come from a partition. -/
namespace Horos.Observation
open Horos.Projection
variable {H : Type} {A : Set (H → ℝ)}

structure Closed (A : Set (H → ℝ)) : Prop where
  const : ∀ c : ℝ, (fun _ => c) ∈ A
  add : ∀ {f g}, f ∈ A → g ∈ A → f + g ∈ A
  sub : ∀ {f g}, f ∈ A → g ∈ A → f - g ∈ A
  mul : ∀ {f g}, f ∈ A → g ∈ A → f * g ∈ A

/-- Two histories agree precisely when every observation agrees on them. -/
def profile (A : Set (H → ℝ)) (x : H) : A → ℝ := fun f => f.val x

/-- Multiply separating factors. A factor for x,y is one at x and zero at y. -/
private theorem isolate (h : Closed A) (x : H) (s : Finset H) :
    ∃ u ∈ A, u x = 1 ∧ ∀ y ∈ s, profile A x ≠ profile A y → u y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, h.const 1, rfl, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨u, hu, one, zero⟩ := ih
    by_cases eq : profile A x = profile A y
    · refine ⟨u, hu, one, ?_⟩
      intro z hz ne
      exact zero z ((Finset.mem_insert.mp hz).resolve_left (fun e => ne (e ▸ eq))) ne
    obtain ⟨g, hg⟩ : ∃ g : A, g.val x ≠ g.val y := not_forall.mp (fun e => eq (funext e))
    let v := fun z => (g.val z - g.val y) * (g.val x - g.val y)⁻¹
    have hv : v ∈ A := h.mul (h.sub g.property (h.const _)) (h.const _)
    refine ⟨u * v, h.mul hu hv, ?_, ?_⟩
    · simp [v, one, mul_inv_cancel₀ (sub_ne_zero.mpr hg)]
    intro z hz ne
    rcases Finset.mem_insert.mp hz with rfl | hs
    · simp [v]
    · simp [zero z hs ne]

/-- Interpolate a class-constant function on a growing finite sample. -/
theorem mem_iff_depends [Fintype H] (h : Closed A) (f : H → ℝ) :
    f ∈ A ↔ History.Depends (profile A) f := by
  refine ⟨fun hf _ _ e => congrFun e ⟨f, hf⟩, ?_⟩
  intro dep
  classical
  have fit (s : Finset H) : ∃ g ∈ A, ∀ y ∈ s, g y = f y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, h.const 0, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨g, hg, agrees⟩ := ih
      obtain ⟨u, hu, one, zero⟩ := isolate h x s
      refine ⟨_, h.add hg (h.mul hu (h.sub (h.const (f x)) hg)), ?_⟩
      intro y hy
      change g y + u y * (f x - g y) = f y
      rcases Finset.mem_insert.mp hy with rfl | hs
      · simp [one]
      by_cases e : profile A x = profile A y
      · simp [agrees y hs, dep e]
      · simp [agrees y hs, zero y hs e]
  obtain ⟨g, hg, eq⟩ := fit Finset.univ
  exact (show g = f from funext fun y => eq y (Finset.mem_univ y)) ▸ hg

theorem closed_iff_fixed [Fintype H] :
    Closed A ↔ ∃ (Z : Type) (π : H → Z), ∀ f, f ∈ A ↔ avg π f = f := by
  constructor
  · intro h
    exact ⟨_, profile A, fun f => (mem_iff_depends h f).trans (avg_eq_iff ..).symm⟩
  rintro ⟨Z, π, fixed⟩
  have mem (f : H → ℝ) := (fixed f).trans (avg_eq_iff ..)
  constructor
  · intro c
    exact (mem _).mpr fun _ _ _ => rfl
  all_goals
    intro f g hf hg
    apply (mem _).mpr
    intro x y e
    simp [(mem _).mp hf e, (mem _).mp hg e]

/-- The plane of affine readings on three equally spaced histories contains
all constants, but squaring (0,1,2) leaves it. No summary has this fixed space. -/
theorem affine_plane_not_fixed :
    let L := {f : Fin 3 → ℝ | f 0 + f 2 = f 1 + f 1}
    ¬ ∃ (Z : Type) (π : Fin 3 → Z), ∀ f, f ∈ L ↔ avg π f = f := by
  intro L fixed
  let x : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then 1 else 2
  have hx : x ∈ L := by norm_num [x, L]
  have bad := (closed_iff_fixed.mpr fixed).mul hx hx
  norm_num [x, L] at bad

end Horos.Observation
