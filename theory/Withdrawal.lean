import Defect
import Preparation

/-! A fixed judgment under withdrawal of arbitrary subsets of reusable materials.
No global state graph is needed to characterize the minimal exact summary.
The support family itself can still be exponentially large. -/

noncomputable section
open scoped Classical
namespace Horos.Withdrawal
open History Projection
variable {U : Type} [Fintype U] [DecidableEq U] (P : Finset U → Prop)

/-- A mask says what remains available. The readout is the decision for
this one judgment. It does not reconstruct or choose a proof. -/
def cuts : System (Finset U) (Finset U) (Unit → ℝ) where
  step M D := M ∩ D
  read M _ := if P M then 1 else 0

def live (M : Finset U) := (frontier P).filter (· ⊆ M)

/-- Discard every material that no complete minimal support still uses. -/
def used (M : Finset U) := (live P M).biUnion id

theorem used_sub (M : Finset U) : used P M ⊆ M :=
  Finset.biUnion_subset.mpr fun _ h => (Finset.mem_filter.mp h).2

theorem mem_live (M S : Finset U) :
    S ∈ live P M ↔ S ∈ frontier P ∧ S ⊆ used P M := by
  constructor
  · intro h
    exact ⟨(Finset.mem_filter.mp h).1, fun _ hx => Finset.mem_biUnion.mpr ⟨S,h,hx⟩⟩
  exact fun h => Finset.mem_filter.mpr ⟨h.1,h.2.trans (used_sub P M)⟩

/-- An incremental update needs only the surviving supports and the mask. -/
theorem update (M D : Finset U) : live P (M ∩ D) = (live P M).filter (· ⊆ D) := by
  ext
  simp [live, Finset.subset_inter_iff, and_assoc]

omit [Fintype U] in
theorem read_iff (M N : Finset U) :
    (cuts P).read M = (cuts P).read N ↔ (P M ↔ P N) := by
  by_cases hm : P M <;> by_cases hn : P N <;> simp [funext_iff, cuts, hm, hn]

variable (mono : Monotone P)
include mono

theorem live_closed : (cuts P).Closed (live P) := by
  have ok (M : Finset U) : P M ↔ (live P M).Nonempty :=
    (frontier_exact mono M).symm.trans (by simp [Delivers, live, Finset.filter_nonempty_iff])
  constructor
  · intro M N e
    rw [read_iff, ok, ok, e]
  · intro D M N e
    change live P (M ∩ D) = live P (N ∩ D)
    rw [update, update, e]

/-- Any missing support supplies its own single distinguishing experiment. -/
theorem test_support {S : Finset U} (hs : S ∈ frontier P) (M : Finset U) :
    P (M ∩ S) ↔ S ∈ live P M := by
  obtain ⟨ok, minimal⟩ := mem_frontier.mp hs
  rw [live, Finset.mem_filter, and_iff_right hs]
  constructor
  · intro h
    by_contra bad
    exact minimal _ ⟨Finset.inter_subset_right, fun sub => bad (sub.trans Finset.inter_subset_left)⟩ h
  exact fun sub => mono (Finset.subset_inter sub (Finset.Subset.refl S)) ok

theorem same_iff (M N : Finset U) :
    (cuts P).Same M N ↔ live P M = live P N := by
  refine ⟨fun eq => ?_, fun e => (live_closed P mono).preserves e⟩
  ext S
  by_cases hs : S ∈ frontier P
  · rw [← test_support P mono hs, ← test_support P mono hs]
    exact (read_iff P _ _).mp ((System.Same.step eq S).now)
  simp [live, hs]

theorem same_used (M N : Finset U) :
    (cuts P).Same M N ↔ used P M = used P N := by
  rw [same_iff P mono]
  constructor
  · intro e
    rw [used, used, e]
  intro e
  ext S
  rw [mem_live, mem_live, e]

/-- Every union of minimal supports occurs, even if several subfamilies
have the same union. Count the distinct unions, including the empty one. -/
def unions := (frontier P).powerset.image (fun T => T.biUnion id)

theorem profile_width : width (cuts P).profile = (unions P).card := by
  have eq : width (cuts P).profile = width (used P) :=
    le_antisymm (width_mono fun _ _ e => (same_used P mono _ _).mpr e)
      (width_mono fun _ _ e => (same_used P mono _ _).mp e)
  rw [eq, width, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro M
  constructor
  · rintro ⟨N,rfl⟩
    exact Finset.mem_image.mpr ⟨live P N, Finset.mem_powerset.mpr
      (Finset.filter_subset _ _),rfl⟩
  intro h
  obtain ⟨T,sub,rfl⟩ := Finset.mem_image.mp h
  refine ⟨T.biUnion id, le_antisymm (used_sub ..) ?_⟩
  intro x hx
  obtain ⟨S,hs,mem⟩ := Finset.mem_biUnion.mp hx
  refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mp sub hs, ?_⟩,mem⟩
  exact fun _ hy => Finset.mem_biUnion.mpr ⟨S,hs,hy⟩

theorem rank_budget (r : ℕ) :
    (∃ (Z : Type) (π : Finset U → Z), defect π (cuts P) = 0 ∧ (proj π).rank ≤ r) ↔
      (unions P).card ≤ r := by
  rw [exact_budget, profile_width P mono]

omit mono in
/-- Instantiation for actual conditional constructions. The same answer x
is required in every stock, and adding materials keeps all earlier links. -/
theorem offers_width {X : Type} (book : Finset U → List Link)
    (extendsBook : ∀ M N, M ⊆ N → book M ⊆ book N) (Q : X → Prop) (x : X) :
    let can := fun M => Discovery.Offers (book M) Q x
    width (cuts can).profile = (unions can).card :=
  profile_width _ fun {M N} sub h => h.mono (extendsBook M N sub)

omit mono

/-- In the worst case every subset must remain distinguishable, even for
one yes/no observation. Querying a single remaining material recovers its bit. -/
theorem alternatives :
    width (cuts (fun M : Finset U => M.Nonempty)).profile = 2 ^ Fintype.card U := by
  let P := fun M : Finset U => M.Nonempty
  have inj : Function.Injective (cuts P).profile := by
    intro M N eq
    ext u
    have e := (read_iff P _ _).mp ((System.Same.step eq {u}).now)
    simpa [cuts, P, Finset.Nonempty] using e
  rw [width, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_finset]

/-- The same number of items used in one conjunctive proof needs only two
summary states. A missing item can never come back under these operations. -/
theorem conjunction [Nonempty U] :
    width (cuts (fun M : Finset U => M = Finset.univ)).profile = 2 := by
  let P := fun M : Finset U => M = Finset.univ
  have inc : Monotone P := by
    intro M N sub h
    change M = Finset.univ at h
    exact le_antisymm (Finset.subset_univ _) (h ▸ sub : Finset.univ ⊆ N)
  have fs : frontier P = {Finset.univ} := by
    ext S
    rw [mem_frontier, Finset.mem_singleton]
    refine ⟨And.left, ?_⟩
    rintro rfl
    exact ⟨rfl, fun T sub eq => sub.2 (by rw [show T = Finset.univ from eq])⟩
  have sets : unions P = {∅, Finset.univ} := by
    rw [unions, fs]
    have powers : ({Finset.univ} : Finset (Finset U)).powerset = {∅, {Finset.univ}} := by
      ext
      simp [Finset.subset_singleton_iff]
    rw [powers]
    simp
  change width (cuts P).profile = 2
  rw [profile_width P inc, sets, Finset.card_insert_of_notMem, Finset.card_singleton]
  exact fun h => Finset.univ_nonempty.ne_empty (Finset.mem_singleton.mp h).symm

end Horos.Withdrawal
