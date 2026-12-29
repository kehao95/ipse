import Frontier
import Mathlib.Data.Fintype.Powerset

/-! One stock of reusable materials must serve whichever goal arrives.
Each P g already includes the permitted ways to complete that goal.
Capacity counts distinct stored items, not the work of discovering them. -/

namespace Horos.Preparation
variable {G U : Type}

/-- Choose the stock before seeing the goal. The proof may depend on the goal. -/
abbrev Ready (P : G → Finset U → Prop) (goals : Finset G) (M : Finset U) : Prop :=
  ∀ g ∈ goals, P g M

section Supports
variable [Fintype U] (P : G → Finset U → Prop) (mono : ∀ g, Monotone (P g))
include mono

theorem ready_iff (goals : Finset G) (M : Finset U) :
    Ready P goals M ↔ ∀ g ∈ goals, Delivers (frontier (P g)) M :=
  forall_congr' fun g => forall_congr' fun _ => (frontier_exact (mono g) M).symm

/-- Optimizing the shared stock is exactly minimizing the size of the
union of chosen minimal supports. Empty and impossible goals need no exception. -/
theorem budget_iff [DecidableEq U] (goals : Finset G) (b : ℕ) :
    (∃ M : Finset U, M.card ≤ b ∧ Ready P goals M) ↔
    ∃ S : G → Finset U, (∀ g ∈ goals, S g ∈ frontier (P g)) ∧
      (goals.biUnion S).card ≤ b := by
  classical
  constructor
  · rintro ⟨M, cost, h⟩
    have avail := (ready_iff P mono goals M).mp h
    have select : ∀ g, ∃ S : Finset U, g ∈ goals → S ∈ frontier (P g) ∧ S ⊆ M := by
      intro g
      by_cases hg : g ∈ goals
      · obtain ⟨S, mem, sub⟩ := avail g hg
        exact ⟨S, fun _ => ⟨mem, sub⟩⟩
      · exact ⟨∅, fun h => (hg h).elim⟩
    obtain ⟨S, pick⟩ := Classical.skolem.mp select
    have sub : goals.biUnion S ⊆ M := Finset.biUnion_subset.mpr fun g hg => (pick g hg).2
    exact ⟨S, fun g hg => (pick g hg).1, (Finset.card_le_card sub).trans cost⟩
  · rintro ⟨S, mem, cost⟩
    refine ⟨goals.biUnion S, cost, (ready_iff P mono ..).mpr ?_⟩
    exact fun g hg => ⟨S g, mem g hg, fun _ hx => Finset.mem_biUnion.mpr ⟨g, hg, hx⟩⟩

/-- An attained capacity, leaving impossible requests without a finite cost. -/
abbrev Costs (P : G → Finset U → Prop) (goals : Finset G) (n : ℕ) : Prop :=
  (∃ M : Finset U, M.card = n ∧ Ready P goals M) ∧
    ∀ M : Finset U, Ready P goals M → n ≤ M.card

/-- A minimum exists at n exactly when the feasible union budgets start at n. -/
theorem costs_iff [DecidableEq U] (goals : Finset G) (n : ℕ) :
    Costs P goals n ↔ ∀ b, n ≤ b ↔
    ∃ S : G → Finset U, (∀ g ∈ goals, S g ∈ frontier (P g)) ∧
      (goals.biUnion S).card ≤ b := by
  simp_rw [← budget_iff P mono goals]
  constructor
  · rintro ⟨⟨M, rfl, h⟩, low⟩ b
    exact ⟨fun le => ⟨M, le, h⟩, fun ⟨N, le, ok⟩ => (low N ok).trans le⟩
  · intro h
    have low : ∀ M : Finset U, Ready P goals M → n ≤ M.card :=
      fun M ok => (h M.card).mpr ⟨M, le_rfl, ok⟩
    obtain ⟨M, le, ok⟩ := (h n).mp le_rfl
    exact ⟨⟨M, le_antisymm le (low M ok), ok⟩, low⟩

end Supports

/-- Item p (false) serves a,b. Item q (true) serves b,c. -/
abbrev uses (g : Fin 3) (M : Finset Bool) :=
  (g ≠ 2 ∧ false ∈ M) ∨ (g ≠ 0 ∧ true ∈ M)

theorem uses_mono (g : Fin 3) : Monotone (uses g) := by
  rintro M N sub (⟨hg, h⟩ | ⟨hg, h⟩)
  · exact .inl ⟨hg, sub h⟩
  · exact .inr ⟨hg, sub h⟩

/-- Each pair costs one, as does the intersection. The union needs both items. -/
theorem non_submodular :
    let ab : Finset (Fin 3) := {0, 1}
    let bc : Finset (Fin 3) := {1, 2}
    ∃ i j k l, Costs uses ab i ∧ Costs uses bc j ∧ Costs uses (ab ∪ bc) k ∧
      Costs uses (ab ∩ bc) l ∧ i + j < k + l := by
  dsimp only
  refine ⟨1, 1, 2, 1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! A cell can use its row (false) or its column (true). -/
abbrev covers (g : Bool × Bool) (M : Finset (Bool × Bool)) :=
  (false, g.1) ∈ M ∨ (true, g.2) ∈ M

theorem covers_mono (g : Bool × Bool) : Monotone (covers g) :=
  fun _ _ sub h => h.imp (fun a => sub a) (fun a => sub a)

/-- Both snapshots cover the four cells. Every one-for-one exchange loses a cell. -/
theorem no_exchange :
    let rows : Finset (Bool × Bool) := {(false, false), (false, true)}
    let cols : Finset (Bool × Bool) := {(true, false), (true, true)}
    let cells := rows ∪ cols
    Ready covers cells rows ∧ Ready covers cells cols ∧
    ∀ r ∈ rows, ∀ c ∈ cols, ¬ Ready covers cells (insert c (rows.erase r)) := by
  decide

end Horos.Preparation
