import Discovery
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A visible parameter u selects one correction for every hidden x.
Pointwise optimality compares all real corrections, including negative ones. -/

namespace Horos.Residual
variable {U X : Type} {L B : U → X → ℝ} {F G : U → ℝ} {w : U → X}

def Upper (L B : U → X → ℝ) (F : U → ℝ) := ∀ u x, L u x ≤ B u x + F u
def Attained (L B : U → X → ℝ) (F : U → ℝ) (w : U → X) :=
  ∀ u, L u (w u) = B u (w u) + F u
def Least (L B : U → X → ℝ) (F : U → ℝ) :=
  Upper L B F ∧ ∀ u s, (∀ x, L u x ≤ B u x + s) → F u ≤ s

/-- Arbitrarily close witnesses characterize least real corrections exactly. -/
theorem least_iff :
    Least L B F ↔ Upper L B F ∧ ∀ u ε, 0 < ε → ∃ x, B u x + F u - ε < L u x := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun u ε pos => ?_⟩
    by_contra! bad
    have := h u (F u - ε) (fun x => by rw [← add_sub_assoc]; exact bad x)
    linarith
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun u s bound => le_of_forall_pos_lt_add fun ε pos => ?_⟩
    obtain ⟨x, hx⟩ := h u ε pos
    linarith [bound x]

theorem least_of_attained (hu : Upper L B F) (ha : Attained L B F w) : Least L B F :=
  ⟨hu, fun u _ h => le_of_add_le_add_left ((ha u) ▸ h (w u) : B u (w u) + F u ≤ _)⟩

theorem unique (hf : Least L B F) (hg : Least L B G) : F = G :=
  funext fun u => le_antisymm (hf.2 u _ (hg.1 u)) (hg.2 u _ (hf.1 u))

theorem recover (hu : Upper L B F) (u : U) (hz : F u = 0) : ∀ x, L u x ≤ B u x := by
  intro x
  simpa only [hz, add_zero] using hu u x

/-- A strictly positive repair needs an actual violation of the old bound. -/
theorem positive_iff (h : Least L B F) (u : U) :
    0 < F u ↔ ∃ x, B u x < L u x := by
  constructor
  · intro pos
    by_contra! all
    exact pos.not_ge (h.2 u 0 (fun x => by simpa only [add_zero] using all x))
  · rintro ⟨x, hx⟩
    linarith [h.1 u x]

/-- The six joint obligations from the residual experiment, including the old premise P. -/
structure Certificate (P : U → Prop) (L B : U → X → ℝ) (F : U → ℝ) (w : U → X) : Prop where
  upper : Upper L B F
  attained : Attained L B F w
  minimal : ∀ u s, (∀ x, L u x ≤ B u x + s) → F u ≤ s
  nonnegative : ∀ u, 0 ≤ F u
  vanishes : ∀ u, P u → F u = 0
  recovered : ∀ u, P u → ∀ x, L u x ≤ B u x

theorem certify {P : U → Prop} (hu : Upper L B F) (ha : Attained L B F w)
    (nn : ∀ u, 0 ≤ F u) (vanish : ∀ u, P u → F u = 0) : Certificate P L B F w :=
  ⟨hu, ha, (least_of_attained hu ha).2, nn, vanish, fun u h => recover hu u (vanish u h)⟩

/-- The open half-line has a sharp upper bound at its missing endpoint. -/
theorem sharp_without_witness :
    let f := fun (_ : Unit) (x : {x : ℝ // 0 < x}) => 1 - x.val
    Least f (fun _ _ => 0) (fun _ => 1) ∧
    ¬ ∃ w, Attained f (fun _ _ => 0) (fun _ => 1) w := by
  intro f
  constructor
  · apply least_iff.mpr
    constructor
    · intro u x
      dsimp [f]
      linarith [x.property]
    · intro u ε pos
      exact ⟨⟨ε / 2, by linarith⟩, by dsimp [f]; linarith⟩
  · rintro ⟨w, h⟩
    have e := h ()
    dsimp [f] at e
    linarith [(w ()).property]

def diagonal (u : ℝ × ℝ) := u.1 = u.2

/-- Removing equality of the two observations in the original transfer problem. -/
theorem gap :
    Certificate diagonal (fun _ v => |v.1 - v.2|)
      (fun u v => 2 * max |v.1 - u.1| |v.2 - u.2|)
      (fun u => |u.1 - u.2|) (fun u => u) := by
  apply certify
  · rintro ⟨p,q⟩ ⟨a,b⟩
    dsimp
    have h := abs_sub_le p q b
    rw [abs_sub_comm q b] at h
    linarith [abs_sub_le a p b, le_max_left |a-p| |b-q|, le_max_right |a-p| |b-q|]
  · intro u
    simp
  · exact fun _ => abs_nonneg _
  · exact fun u e => by simp [show u.1 = u.2 from e]

/-- A continuum of weights. k = 1 gives the midpoint, k = 3 the weighted example. -/
theorem weighted (k : ℝ) (hk : 0 < k) :
    Certificate diagonal (fun u _ => |u.2 - u.1|)
      (fun u x => max (k * |x - u.1|) |u.2 - x|)
      (fun u => |u.2 - u.1| / (k + 1)) (fun u => (k * u.1 + u.2) / (k + 1)) := by
  have pos : 0 < k + 1 := by linarith
  apply certify
  · rintro ⟨p,q⟩ x
    dsimp
    let m := max (k * |x - p|) |q - x|
    have h₁ : k * |x - p| ≤ m := le_max_left _ _
    have h₂ : |q - x| ≤ m := le_max_right _ _
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_add, mul_div_cancel₀ _ pos.ne']
    change _ ≤ (k + 1) * m + _
    linarith [mul_le_mul_of_nonneg_left (abs_sub_le q x p) hk.le,
      mul_le_mul_of_nonneg_left h₂ hk.le]
  · rintro ⟨p,q⟩
    dsimp
    have l : (k*p+q)/(k+1) - p = (q-p)/(k+1) := by field_simp; ring
    have r : q - (k*p+q)/(k+1) = k*((q-p)/(k+1)) := by field_simp; ring
    rw [l, r, abs_mul, abs_of_pos hk, max_self, abs_div, abs_of_pos pos]
    field_simp
  · exact fun u => div_nonneg (abs_nonneg _) pos.le
  · rintro ⟨p,q⟩ e
    change p = q at e
    simp [e]

theorem midpoint :
    Certificate diagonal (fun u _ => |u.1 - u.2|)
      (fun u x => max |x - u.1| |x - u.2|)
      (fun u => |u.1 - u.2| / 2) (fun u => (u.1 + u.2) / 2) := by
  simpa only [one_mul, one_add_one_eq_two, abs_sub_comm] using weighted 1 zero_lt_one

/-- The other triangle route survives withdrawal of the diagonal premise. -/
theorem zero_correction :
    Certificate diagonal (fun _ v => |v.1 - v.2|)
      (fun u v => |v.1 - u.1| + max |u.1 - v.2| |u.2 - v.2|)
      (fun _ => 0) (fun u => (u.1, u.2)) := by
  apply certify
  · rintro ⟨p,q⟩ ⟨x,y⟩
    dsimp
    rw [add_zero]
    exact (abs_sub_le x p y).trans (add_le_add le_rfl (le_max_left _ _))
  · rintro ⟨p,q⟩
    simp
  · exact fun _ => le_rfl
  · exact fun _ _ => rfl

/-! A new witness may make the original obligation easier to discharge.
Requiring attainment can also discard the only correct answer. -/

def attain (L B : U → X → ℝ) : Refinement (Least L B)
    (fun z : (U → ℝ) × (U → X) => Upper L B z.1 ∧ Attained L B z.1 z.2) :=
  ⟨Prod.fst, fun _ h => least_of_attained h.1 h.2⟩

theorem attain_not_exact :
    ¬ (attain (fun (_ : Unit) (x : {x : ℝ // 0 < x}) => 1 - x.val) (fun _ _ => 0)).Exact := by
  intro cover
  obtain ⟨⟨F, w⟩, ⟨_, hw⟩, eq⟩ := cover _ sharp_without_witness.1
  change F = _ at eq
  subst F
  exact sharp_without_witness.2 ⟨w, hw⟩

def approximate (L B : U → X → ℝ) : Refinement (Least L B)
    (fun z : (U → ℝ) × (U → {ε : ℝ // 0 < ε} → X) =>
      Upper L B z.1 ∧ ∀ u ε, B u (z.2 u ε) + z.1 u - ε.val < L u (z.2 u ε)) :=
  ⟨Prod.fst, fun z h => least_iff.mpr ⟨h.1, fun u ε pos =>
    ⟨z.2 u ⟨ε, pos⟩, h.2 u ⟨ε, pos⟩⟩⟩⟩

/-- Choice shows that a witness family exists, without finding it algorithmically. -/
theorem approximate_exact (L B : U → X → ℝ) : (approximate L B).Exact := by
  intro F best
  obtain ⟨upper, close⟩ := least_iff.mp best
  exact ⟨⟨F, fun u ε => (close u ε.val ε.property).choose⟩,
    ⟨upper, fun u ε => (close u ε.val ε.property).choose_spec⟩, rfl⟩

/-- The exact domain of the old bound may include points outside the old premise. -/
theorem Certificate.old_iff {P : U → Prop} (h : Certificate P L B F w) (u : U) :
    (∀ x, L u x ≤ B u x) ↔ F u = 0 := by
  constructor
  · intro old
    exact le_antisymm (h.minimal u 0 (fun x => by simpa using old x)) (h.nonnegative u)
  · exact recover h.upper u

/-- Over the reals, the diagonal is also necessary for the uniform HorosGap bound. -/
theorem gap_iff (p q : ℝ) :
    (∀ a b : ℝ, |a - b| ≤ 2 * max |a - p| |b - q|) ↔ p = q := by
  simpa only [Prod.forall, abs_eq_zero, sub_eq_zero] using gap.old_iff (p, q)

end Horos.Residual
