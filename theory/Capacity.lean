import History
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Finite

/-! How many summary values are needed to handle every allowed continuation?
The argument counts occupied classes, never all possible label names. -/

namespace Horos.History
variable {H Z Y O A : Type}

noncomputable def width (π : H → Z) := Nat.card (Set.range π)

/-- Refining a partition gives a surjection back to the old classes. -/
private theorem collapse {π : H → Z} {ρ : H → Y} (e : Depends π ρ) :
    ∃ g : Set.range π → Set.range ρ, Function.Surjective g ∧
      ∀ h, g (Set.rangeFactorization π h) = Set.rangeFactorization ρ h := by
  obtain ⟨g,hg⟩ := (factor_iff π (Set.rangeFactorization ρ)).mpr
    (fun _ _ eq => Subtype.ext (e eq))
  refine ⟨g, ?_, hg⟩
  intro z
  obtain ⟨h,rfl⟩ := Set.rangeFactorization_surjective z
  exact ⟨_,hg h⟩

theorem width_mono [Finite H] {π : H → Z} {ρ : H → Y} (e : Depends π ρ) :
    width ρ ≤ width π := by
  obtain ⟨g,onto,_⟩ := collapse e
  exact Nat.card_le_card_of_surjective g onto

theorem width_strict [Fintype H] {π : H → Z} {ρ : H → Y}
    (e : Depends π ρ) (loss : ¬ Depends ρ π) : width ρ < width π := by
  classical
  obtain ⟨g,onto,hg⟩ := collapse e
  unfold width
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective g onto
  intro mono
  apply loss
  intro h k same
  have eq : Set.rangeFactorization π h = Set.rangeFactorization π k :=
    mono (by rw [hg, hg]; exact Subtype.ext same)
  exact congrArg Subtype.val eq

namespace System
variable (X : System H A O)

/-- The exact capacity threshold. The range of the full future profile is a
mathematical witness. Below we obtain the same partition by finite refinement. -/
theorem capacity_iff [Finite H] (r : ℕ) :
    (∃ (Z : Type) (π : H → Z), X.Closed π ∧ width π ≤ r) ↔ width X.profile ≤ r := by
  constructor
  · rintro ⟨_,π,ok,hr⟩
    have e : Depends π X.profile := fun _ _ eq => ok.preserves eq
    exact (width_mono e).trans hr
  exact fun h => ⟨_, X.profile, (coarsest X).1, h⟩

/-- A proper one-action refinement consumes at least one additional class. -/
theorem refine_width [Fintype H] (π : H → Z) (a : A) (h k : H)
    (same : π h = π k) (diff : π (X.step h a) ≠ π (X.step k a)) :
    width π < width (X.refineAt π a) :=
  width_strict (fun _ _ e => congrArg Prod.fst e)
    (fun back => diff (congrArg Prod.snd (back same)))

/-- The executable, simultaneous update. Every successor reads the previous
round. The table is a specification, not a requirement to store all pairs. -/
def table [Fintype A] [DecidableEq O] : ℕ → H → H → Bool
  | 0, h, k => decide (X.read h = X.read k)
  | n+1, h, k => table n h k &&
      decide (∀ a, table n (X.step h a) (X.step k a) = true)

section
variable [Fintype A] [DecidableEq O]

theorem table_iff (n : ℕ) (h k : H) : X.table n h k = true ↔ X.Agree n h k := by
  induction n generalizing h k with
  | zero => simp [table, Agree]
  | succ n ih => simp [table, Agree, ih]

theorem row_iff (n : ℕ) (h k : H) : X.table n h = X.table n k ↔ X.Agree n h k := by
  constructor
  · intro e
    apply (X.table_iff n h k).mp
    rw [e, table_iff, agree_iff]
    exact fun _ _ => rfl
  intro same
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [table_iff, table_iff, agree_iff, agree_iff]
  exact forall_congr' fun w => forall_congr' fun hw => by
    rw [(X.agree_iff n h k).mp same w hw]

variable [Fintype H]

theorem table_le (n : ℕ) : width (X.table n) ≤ width X.profile := by
  apply width_mono
  intro h k e
  rw [row_iff, agree_iff]
  exact fun w _ => congrFun e w

theorem unstable_grows {n : ℕ} (st : ¬ X.Stable n) :
    width (X.table n) < width (X.table (n+1)) := by
  apply width_strict
  · intro h k eq
    exact (X.row_iff n h k).mpr ((X.row_iff (n+1) h k).mp eq).1
  · exact fun e => st (fun h k same => (X.row_iff (n+1) h k).mp (e ((X.row_iff n h k).mpr same)))

/-- When the partition stops changing, it covers unbounded futures. -/
theorem stable_exact {n : ℕ} (st : X.Stable n) :
    X.Closed (X.table n) ∧ width (X.table n) = width X.profile := by
  have both (h k : H) : X.table n h = X.table n k ↔ X.profile h = X.profile k :=
    (X.row_iff n h k).trans (stable_iff_same st)
  have closed : X.Closed (X.table n) := by
    refine ⟨fun _ _ e => Same.now ((both _ _).mp e), ?_⟩
    exact fun a _ _ e => (both _ _).mpr (Same.step ((both _ _).mp e) a)
  exact ⟨closed, le_antisymm (X.table_le n) (width_mono (fun _ _ e => closed.preserves e))⟩

/-- Each strict round consumes a new distinction that every closed solution
must retain. This bounds rounds, not running time or memory. -/
theorem rounds : ∃ n ≤ width X.profile - width X.read, X.Stable n := by
  have bound (m i : ℕ) (b : width X.profile ≤ width (X.table i) + m) :
      ∃ n ≤ i + m, X.Stable n := by
    induction m generalizing i with
    | zero =>
      refine ⟨i, le_rfl, ?_⟩
      by_contra fail
      have := X.unstable_grows fail
      have := X.table_le (i+1)
      omega
    | succ m ih =>
      by_cases st : X.Stable i
      · exact ⟨i, by omega, st⟩
      have := X.unstable_grows st
      obtain ⟨n, hn, ok⟩ := ih (i+1) (by omega)
      exact ⟨n, by omega, ok⟩
  have base : width X.read ≤ width (X.table 0) :=
    width_mono fun h k e => (X.row_iff 0 h k).mp e
  simpa only [Nat.zero_add] using bound (width X.profile - width X.read) 0 (by omega)

/-- A stopping test available to a finite worker. The two partitions are
nested, so equal class counts suffice. -/
def count (n : ℕ) : ℕ := (Finset.univ.image (X.table n)).card

theorem count_eq (n : ℕ) : X.count n = width (X.table n) := by
  unfold count width
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Set.mem_range])

theorem stop {n : ℕ} (eq : X.count n = X.count (n+1)) :
    X.Closed (X.table n) ∧ X.count n = width X.profile := by
  rw [count_eq, count_eq] at eq
  rw [count_eq]
  exact X.stable_exact (by_contra fun h => (X.unstable_grows h).ne eq)

/-- Before stabilization there must already be more classes than elapsed
rounds. This statement also handles the empty state space. -/
theorem unstable_lower {n : ℕ} (st : ¬ X.Stable n) : n < X.count n := by
  rw [count_eq]
  induction n with
  | zero =>
    by_contra bad
    apply st
    intro h _ _
    have : Nonempty (Set.range (X.table 0)) := ⟨Set.rangeFactorization (X.table 0) h⟩
    exact (bad Nat.card_pos).elim
  | succ n ih =>
    have prev : ¬ X.Stable n := by
      intro stable
      apply st
      intro h k eq
      have same := (stable_iff_same stable).mp eq.1
      exact (X.agree_iff _ _ _).mpr fun w _ => congrFun same w
    exact lt_of_le_of_lt (ih prev) (X.unstable_grows prev)

/-- A rank-r decision needs tests only through depth r. One may stop earlier
at a plateau or as soon as the count exceeds the budget. This reference
decision enumerates states and actions, not the future set of all words. -/
def fits (r : ℕ) : Bool := decide (X.count r ≤ r)

theorem fits_iff (r : ℕ) :
    X.fits r = true ↔ ∃ (Z : Type) (π : H → Z), X.Closed π ∧ width π ≤ r := by
  rw [capacity_iff, fits, decide_eq_true_eq]
  constructor
  · intro ok
    have stable : X.Stable r := by_contra fun no => (not_lt.mpr ok) (X.unstable_lower no)
    rwa [count_eq, (X.stable_exact stable).2] at ok
  · rw [count_eq]
    exact (X.table_le r).trans

end
end System

namespace CapacityExample

/-- Two independent ways to prove a target. The next action withdraws
one named support. The readout says whether any proof is still available. -/
def withdraw : System (Bool × Bool) Bool Bool where
  read h := h.1 || h.2
  step h a := if a then (false, h.2) else (h.1, false)

theorem capacity_check : withdraw.fits 3 = false ∧ withdraw.fits 4 = true := by decide

theorem two_to_four :
    withdraw.count 0 = 2 ∧ withdraw.count 1 = 4 ∧ width withdraw.profile = 4 := by
  have next : withdraw.count 1 = withdraw.count 2 := by decide
  rw [← (withdraw.stop next).2]
  decide

/-- One state is sufficient here. Forcing exactly two occupied states
makes an exact summary impossible, even though three also suffice. -/
def cycle : System (Fin 3) Unit Unit where
  step h _ := h + 1
  read _ := ()

theorem cycle_fits : cycle.fits 1 = true ∧ cycle.fits 2 = true := by decide

theorem skipped_width {Z : Type} (π : Fin 3 → Z) (ok : cycle.Closed π) :
    width π = 1 ∨ width π = 3 := by
  by_cases hi : Function.Injective π
  · right
    rw [width, Nat.card_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]
  left
  have turn (i j : Fin 3) (e : π i = π j) : π (i+1) = π (j+1) := ok.2 () e
  have force : ∀ i j : Fin 3, i ≠ j →
      ∀ a b : Fin 3, (a = b ∨ (a,b) = (i,j) ∨ (a,b) = (j,i) ∨
        (a,b) = (i+1,j+1) ∨ (a,b) = (j+1,i+1) ∨
        (a,b) = (i+1+1,j+1+1) ∨ (a,b) = (j+1+1,i+1+1)) := by decide
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,e,ne⟩ := hi
  have constant (a b : Fin 3) : π a = π b := by
    rcases force i j ne a b with rfl|h|h|h|h|h|h
    · rfl
    all_goals simp only [Prod.mk.injEq] at h
    all_goals rw [h.1, h.2]
    all_goals first | exact e | exact e.symm | exact turn _ _ e | exact turn _ _ e.symm |
      exact turn _ _ (turn _ _ e) | exact turn _ _ (turn _ _ e.symm)
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨Set.rangeFactorization π 0⟩⟩
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  exact Subtype.ext (constant a b)

end CapacityExample
end Horos.History
