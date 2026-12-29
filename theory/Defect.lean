import Projection
import Capacity

/-! A summary loses no declared readout or one-step update exactly when the
two squared defects vanish. Histories, operations and the panel of readouts
are finite. The labels of the summary need not be finite. -/

noncomputable section
open scoped Classical
namespace Horos.Projection
open History

variable {H Z A U : Type} [Fintype H] (π : H → Z)

/-- Pull a future test back to the present. Rows are indexed by the old state. -/
def pull (t : H → H) : Matrix H H ℝ :=
  Matrix.of fun h k => if t h = k then 1 else 0

theorem pull_mulVec (t : H → H) (f : H → ℝ) :
    (pull t).mulVec f = f ∘ t := by
  funext h
  simp [Matrix.mulVec, dotProduct, pull, ite_mul]

def leak (t : H → H) : Matrix H H ℝ := (1 - proj π) * pull t * proj π

theorem leak_action (t : H → H) (f : H → ℝ) :
    (leak π t).mulVec f = avg π f ∘ t - avg π (avg π f ∘ t) := by
  rw [leak, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, proj_mulVec, pull_mulVec, proj_mulVec]

/-- An indicator of a single destination class witnesses any bad transition. -/
theorem leak_eq_zero_iff (t : H → H) :
    leak π t = 0 ↔ Depends π (π ∘ t) := by
  constructor
  · intro clean h k same
    let f : H → ℝ := fun x => if π x = π (t h) then 1 else 0
    have known : avg π f = f := (avg_eq_iff π f).mpr fun i j e => by simp [f, e]
    have hz := leak_action π t f
    rw [clean, Matrix.zero_mulVec, known] at hz
    have agrees := (avg_eq_iff π (f ∘ t)).mp (sub_eq_zero.mp hz.symm).symm same
    by_contra bad
    have ne : π (t k) ≠ π (t h) := Ne.symm bad
    simp [Function.comp, f, ne] at agrees
  · intro stable
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [leak_action, Matrix.zero_mulVec, sub_eq_zero, eq_comm, avg_eq_iff]
    exact fun _ _ e => avg_depends π _ (stable e)

private theorem sums_zero {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    (∑ i, f i) = 0 ↔ ∀ i, f i = 0 := by
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i),
    Finset.mem_univ, forall_true_left]

def frobSq (M : Matrix H H ℝ) : ℝ := ∑ h, ∑ k, (M h k)^2

theorem frobSq_nonneg (M : Matrix H H ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_zero_iff (M : Matrix H H ℝ) : frobSq M = 0 ↔ M = 0 := by
  refine (sums_zero (f := fun h => ∑ k, (M h k)^2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [← Matrix.ext_iff]
  exact forall_congr' fun h => (sums_zero (f := fun k => (M h k)^2)
    (fun _ => sq_nonneg _)).trans (forall_congr' fun _ => sq_eq_zero_iff)

variable [Fintype A] [Fintype U] (X : System H A (U → ℝ))

/-- The residuals diagnose a representation. A fractional average never
authorizes a proof. All declared observations and all actions participate. -/
def defect : ℝ :=
  (∑ u, ∑ h, (X.read h u - avg π (fun k => X.read k u) h)^2) +
  ∑ a, frobSq (leak π (fun x => X.step x a))

theorem defect_eq_zero_iff : defect π X = 0 ↔ X.Closed π := by
  let R := fun u h => X.read h u - avg π (fun k => X.read k u) h
  let L := fun a => leak π (fun x => X.step x a)
  have r (u : U) : 0 ≤ ∑ h, (R u h)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have l (a : A) : 0 ≤ frobSq (L a) := frobSq_nonneg _
  refine (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg (fun u _ => r u))
    (Finset.sum_nonneg (fun a _ => l a))).trans ?_
  rw [sums_zero r, sums_zero l]
  apply and_congr
  · simp only [R, sums_zero (fun _ => sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro e h k same
      funext u
      exact (e u h).trans ((avg_depends π _ same).trans (e u k).symm)
    · intro e u h
      exact (congrFun ((avg_eq_iff π (fun k => X.read k u)).mpr
        (fun _ _ eq => congrFun (e eq) u)) h).symm
  · exact forall_congr' fun a => (frobSq_zero_iff (L a)).trans
      (leak_eq_zero_iff π (fun x => X.step x a))

/-- This rank bound is both necessary and sufficient over all summaries,
including those with unused labels. It is independent of the matrix norm
chosen to detect a zero residual. -/
theorem exact_budget (r : ℕ) :
    (∃ (Y : Type) (σ : H → Y), defect σ X = 0 ∧ (proj σ).rank ≤ r) ↔
      width X.profile ≤ r := by
  simp_rw [defect_eq_zero_iff, proj_rank]
  exact X.capacity_iff r

end Horos.Projection
