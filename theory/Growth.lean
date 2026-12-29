import Discovery
import History
import Greedy
import Table
import Schedule

namespace Horos

/-! A frozen slice names particular answers. Labels are positions in this
list, never a global enumeration of all possible questions. This projection
only interprets derivability, not tree cost or the time to discover a slice. -/
namespace Discovery

structure Claim where
  X : Type
  question : X → Prop
  answer : X

def Claim.delivered (c : Claim) (N : List Link) := Offers N c.question c.answer
def start : Claim := ⟨Unit, ready, ()⟩

/-- The extra unit argument encodes a unary rule as a binary step. -/
inductive Turn (N : List Link) : Claim → Claim → Claim → Prop where
  | use {X Y : Type} {P : X → Prop} {Q : Y → Prop} (r : Refinement P Q) (y : Y) :
      link r ∈ N → Turn N ⟨Y,Q,y⟩ start ⟨X,P,r.build y⟩
  | both {X : Type} {B : X → Type} (A : X → Prop) (C : ∀ x, B x → Prop)
      (x : X) (y : B x) :
      Turn N ⟨X,A,x⟩ ⟨B x,C x,y⟩ ⟨Sigma B,joint A C,⟨x,y⟩⟩

def slice (N : List Link) (L : List Claim) : Rules (Fin L.length) Empty where
  leaf j S k := L.get j = start ∧ S = ∅ ∧ k = 0
  join a b j k := Turn N (L.get a) (L.get b) (L.get j) ∧ k = 1

variable {N : List Link} {L : List Claim} {p q g : Claim}

theorem Turn.sound (s : Turn N p q g) (hp : p.delivered N) (hq : q.delivered N) :
    g.delivered N := by
  cases s with
  | use r y mem => exact .apply r mem hp
  | both => exact .both hp hq

theorem slice_sound {i : Fin L.length} (h : (slice N L).Reach ∅ i) :
    (L.get i).delivered N := by
  obtain ⟨_, t⟩ := h
  refine t.sound (I := fun j => (L.get j).delivered N) ?_
    (fun s a b => Turn.sound s.1 a b)
  intro j _ _ h _
  rw [show L.get j = start from h.1]
  exact .unit

/-- The same finite fragment suffices in every larger display. -/
private def Visible (N : List Link) (c : Claim) : Prop :=
  ∃ F : List Claim, ∀ L : List Claim, F ⊆ L → ∃ i, L.get i = c ∧ (slice N L).Reach ∅ i

private theorem initial (N : List Link) : Visible N start := by
  refine ⟨[start], fun L sub => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (sub (List.mem_singleton_self _))
  exact ⟨i, hi, 0, .leaf (S := ∅) ⟨hi,rfl,rfl⟩ (by simp)⟩

private theorem combine (s : Turn N p q g) (a : Visible N p) (b : Visible N q) :
    Visible N g := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨B, hb⟩ := b
  refine ⟨g :: A ++ B, fun L sub => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (sub (by simp : g ∈ g :: A ++ B))
  obtain ⟨j, hj, c, t⟩ := ha L (fun _ h => sub (by simp [h]))
  obtain ⟨k, hk, d, u⟩ := hb L (fun _ h => sub (by simp [h]))
  refine ⟨i, hi, c + d + 1, .join (k := 1) ⟨?_,rfl⟩ t u⟩
  rwa [hj, hk, hi]

/-- A particular answer can be delivered iff some finite slice reaches
it. This does not authorize a negative verdict from any one failed slice. -/
theorem finite_slice {X : Type} {P : X → Prop} {x : X} :
    Offers N P x ↔ ∃ (L : List Claim) (i : Fin L.length),
      L.get i = ⟨X,P,x⟩ ∧ (slice N L).layer ∅ L.length i := by
  constructor
  · intro h
    have v : Visible N ⟨X,P,x⟩ := by
      induction h with
      | unit => exact initial N
      | apply r mem _ ih => exact combine (.use r _ mem) ih (initial _)
      | both _ _ a b => exact combine (.both _ _ _ _) a b
    obtain ⟨F, ok⟩ := v
    obtain ⟨i, eq, reach⟩ := ok F (List.Subset.refl _)
    exact ⟨F, i, eq, by simpa using ((slice N F).saturation ∅ i).mpr reach⟩
  · rintro ⟨L, i, eq, ok⟩
    have h := slice_sound (Rules.layer_sound ok)
    rw [eq] at h
    exact h

end Discovery

/-! What a theory lets the next investigator do. Three different questions:
which boundary supplies suffice, what a change of method preserves, and
which questions a particular run answered within budget. -/

open Schedule
variable {J U H Z : Type}

section
variable [Fintype U] {R R' : Rules J U} {j : J}

/-- A complete invariant of a *specified* use: obtaining a bound goal from any
subset of the same external judgments. Internal routes and proofs may differ. -/
theorem routes_iff {j' : J} :
    R.routes j = R'.routes j' ↔ ∀ D, R.Reach D j ↔ R'.Reach D j' := by
  constructor
  · intro e D
    rw [← Rules.routes_exact, ← Rules.routes_exact (R := R'), e]
  · intro h
    exact congrArg frontier (funext fun D => propext (h D))

/-- No uniform decision on exactly the same supplies can split histories
merged by this summary. Conversely, it can answer every one of these queries
on its image, without claiming to reconstruct a witness. -/
theorem can_answer (book : H → Rules J U) (π : H → Z) (j : J) :
    (∃ read : Set.range π → Finset U → Prop,
      ∀ h D, read (Set.rangeFactorization π h) D ↔ (book h).Reach D j) ↔
      History.Depends π (fun h => (book h).routes j) := by
  constructor
  · rintro ⟨read, good⟩ h k eq
    have same : Set.rangeFactorization π h = Set.rangeFactorization π k := Subtype.ext eq
    apply routes_iff.mpr
    intro D
    rw [← good h D, ← good k D, same]
  · intro h
    obtain ⟨recover, eq⟩ := (History.factor_iff _ _).mpr h
    refine ⟨fun z => Delivers (recover z), fun h D => ?_⟩
    simp only [eq, Rules.routes_exact]

/-- Compose the two abstractions. First take minimal supports for one question.
Then allow any sequence of edits to the rule book or target. The resulting
observational equivalence is exact for *all* continuations and supplies. -/
theorem future_routes {A : Type} (book : H → Rules J U) (goal : H → J)
    (edit : H → A → H) (h k : H) :
    let X : History.System H A (Finset (Finset U)) :=
      ⟨edit, fun v => (book v).routes (goal v)⟩
    X.Same h k ↔ ∀ s : List A, ∀ D,
      (book (X.run h s)).Reach D (goal (X.run h s)) ↔
      (book (X.run k s)).Reach D (goal (X.run k s)) := by
  intro X
  exact ⟨fun e s => routes_iff.mp (congrFun e s), fun f => funext fun s => routes_iff.mpr (f s)⟩

/-- Joint requirements use the *same* instantiation. Distilling each family
member into its own supports loses nothing if this shared choice is retained. -/
theorem joint_iff {I X : Type} (book : I → Rules J U) (goal : I → X → J) (D : Finset U) :
    Delivers (frontier (fun S => ∃ x, ∀ i, (book i).Reach S (goal i x))) D ↔
      ∃ x, ∀ i, Delivers ((book i).routes (goal i x)) D := by
  simp only [Rules.routes_exact]
  apply frontier_exact
  rintro _ _ sub ⟨x, ok⟩
  exact ⟨x, fun i => Rules.reachable_mono _ _ sub (ok i)⟩

variable [DecidableEq U]

/-- What is still missing after receiving D? Shrink the old supports.
Any supersets may then be pruned by frontier_exact. The result handles every further supply E, including overlap. -/
theorem remaining_iff (D E : Finset U) :
    Delivers ((R.routes j).image (fun S => S \ D)) E ↔ R.Reach (D ∪ E) j := by
  rw [← Rules.routes_exact]
  constructor
  · rintro ⟨T, ht, sub⟩
    obtain ⟨S, hs, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨S, hs, fun x hx => ?_⟩
    by_cases h : x ∈ D
    · exact Finset.mem_union.mpr (.inl h)
    · exact Finset.mem_union.mpr (.inr (sub (Finset.mem_sdiff.mpr ⟨hx,h⟩)))
  · rintro ⟨S, hs, sub⟩
    refine ⟨_, Finset.mem_image_of_mem _ hs, fun x hx => ?_⟩
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (sub mem)).resolve_left out

/-- For a fixed search policy, the actual stopping condition in this model
is existence of a finite proof tree from *reported* supplies. -/
theorem success_iff {M : Type} (P : Policy U M) (t : U → ℕ) (n : ℕ) :
    success (R.routes j) P t n ↔ R.Reach (reported t (run P t n).1) j :=
  Rules.routes_exact

omit [DecidableEq U] in
/-- Both directions of refinement are necessary to infer equality. A new
shortcut can improve tree cost while leaving this worst-case factor fixed. -/
theorem same_factor (h : ∀ D, R.Reach D j ↔ R'.Reach D j) :
    width (R.routes j) = width (R'.routes j) :=
  congrArg width (routes_iff.mpr h)

/-- A choice made directly from a finite rule table. No list of minimal routes
or privileged information about completion times is supplied. -/
noncomputable def select [DecidableEq J] [Fintype J]
    (T : Table J U) (j : J) (D : Finset U) : Finset U :=
  (Greedy.scan (T.ask j) Dᶜ.toList Dᶜ).1

theorem select_valid [DecidableEq J] [Fintype J] (T : Table J U) (j : J) :
    Selects (T.rules.routes j) (select T j) := by
  intro D wait
  obtain ⟨sub, hit, _⟩ := Greedy.one_pass (T.correct j) (mt Rules.routes_exact.mpr wait)
    Dᶜ.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  exact ⟨sub,hit⟩

/-- End to end, in the abstract work model. The finite table determines the
queries, the scheduler only sees positive reports, and the conclusion is a
finite derivation using these reports. The comparison set need not be minimal. -/
theorem from_supplies [DecidableEq J] [Fintype J] (T : Table J U) (j : J)
    {t : U → ℕ} {D : Finset U} (h : T.rules.Reach D j) (finite : ∀ x ∈ D, 0 < t x) :
    ∃ n ≤ width (T.rules.routes j) * (∑ x ∈ D, t x),
      T.rules.Reach (reported t (run (policy (select T j)) t n).1) j := by
  obtain ⟨S, hs, sub⟩ := Rules.routes_exact.mpr h
  obtain ⟨n, done, bound⟩ := upper_bound_for _ (select_valid T j)
    t S hs (fun x hx => finite x (sub hx))
  rw [one_mul, Nat.add_zero] at bound
  exact ⟨n, bound.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset sub)),
    (success_iff _ _ _).mp done⟩
end

/-! Empirical success is evaluated against a fixed verifier. Absence of a
receipt, rejection, or timeout contributes no answer. Costs here are supplied
by the evaluation protocol, never inferred from proof length. -/
namespace Trial
variable {Q E : Type}
structure Receipt (E : Type) where
  evidence : E
  cost : ℕ

abbrev Method (Q E : Type) := Q → Option (Receipt E)
variable (accept : Q → E → Prop) (B : ℕ)

def Answers (M : Method Q E) (q : Q) :=
  ∃ r, M q = some r ∧ r.cost ≤ B ∧ accept q r.evidence

noncomputable def answered (M : Method Q E) (tests : Finset Q) : Finset Q := by
  classical
  exact tests.filter (Answers accept B M)

theorem checked {M : Method Q E} {tests : Finset Q} {q : Q}
    (h : q ∈ answered accept B M tests) : q ∈ tests ∧ Answers accept B M q :=
  by classical exact Finset.mem_filter.mp h

/-- A strict improvement entails new independent deliveries *net of losses*.
Equal costs or equal library size play no role in this identity. -/
theorem positive_iff [DecidableEq Q] (old new : Method Q E) (tests : Finset Q) :
    let A := answered accept B old tests
    let C := answered accept B new tests
    A.card < C.card ↔ (A \ C).card < (C \ A).card := by
  intro A C
  have f := Finset.card_sdiff_add_card_inter A C
  have g := Finset.card_sdiff_add_card_inter C A
  rw [Finset.inter_comm C A] at g
  omega

/-- Tuning the ordering of a method without making any previously missed
question answerable cannot give a strict improvement. -/
theorem needs_new (old new : Method Q E) (tests : Finset Q)
    (gain : (answered accept B old tests).card < (answered accept B new tests).card) :
    ∃ q ∈ tests, Answers accept B new q ∧ ¬ Answers accept B old q := by
  classical
  by_contra! h
  apply gain.not_ge
  apply Finset.card_le_card
  intro q hq
  obtain ⟨test, ok⟩ := checked accept B hq
  exact Finset.mem_filter.mpr ⟨test, h q test ok⟩
end Trial
end Horos
