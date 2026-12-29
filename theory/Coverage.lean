import Generation

/-! L2 in the absence of resource bounds. Local simulation, compilation to
binary encounters and a sharp arity bound. All laws, even infinite ones,
are permitted. A premise list may be empty or use the same input twice. -/
namespace Ipse.Generation
variable {X K L : Type} {R : Law X K} {U : Law X L} {S : Set X} {x : X}

/-- The union of finite layers already contains all its one-step consequences. -/
theorem omega_fixed (R : Law X K) (S : Set X) :
    layer R (closure R S) 1 = closure R S := by
  apply Set.Subset.antisymm
  · rintro _ (h | ⟨e,he,ok,rfl⟩)
    · exact h
    · exact closed R S e he ok
  · exact fun _ h => Or.inl h

theorem idempotent (R : Law X K) (S : Set X) :
    closure R (closure R S) = closure R S :=
  Set.Subset.antisymm (least (Set.Subset.refl _) (closed R S)) seed

/-- No assumption that different laws use the same set of rule names. -/
def Covers (U : Law X L) (R : Law X K) : Prop :=
  ∀ e ∈ R, e.output ∈ closure U {a | a ∈ e.inputs}

theorem simulation_iff :
    (∀ S, closure R S ⊆ closure U S) ↔ Covers U R := by
  constructor
  · intro all e he
    exact all _ (closed R _ e he fun _ ha => seed ha)
  · intro sim S x hx
    apply least (R := R) (D := closure U S) seed _ hx
    intro e he ok
    exact least (fun a ha => ok a ha) (closed U S) (sim e he)

theorem same_closure_iff :
    (∀ S, closure R S = closure U S) ↔ Covers U R ∧ Covers R U := by
  rw [← simulation_iff,← simulation_iff]
  constructor
  · intro eq
    exact ⟨fun S => (eq S).le,fun S => (eq S).ge⟩
  · exact fun ⟨a,b⟩ S => Set.Subset.antisymm (a S) (b S)

/-- A missed simulation has a canonical barrier. This only refutes
uniform simulation. A particular goal may still have another proof. -/
theorem failure_iff :
    ¬ Covers U R ↔ ∃ e ∈ R, ∃ D, Closed U D ∧ Enabled e D ∧ e.output ∉ D := by
  constructor
  · intro h
    unfold Covers at h
    push Not at h
    obtain ⟨e,he,miss⟩ := h
    exact ⟨e,he,_,closed U _,fun _ ha => seed ha,miss⟩
  · rintro ⟨e,he,D,hD,en,miss⟩ sim
    exact miss (least (fun a ha => en a ha) hD (sim e he))

namespace Pairing

/-- The full instance is retained while consuming its ordered arguments.
Only `fact` packets are deliverables. `unit` carries no fact. -/
inductive Packet (X K : Type) where
  | unit
  | fact (x : X)
  | need (e : Step X K) (head : X) (tail : List X)

open Packet

def packet (e : Step X K) : List X → Packet X K
  | [] => fact e.output
  | a :: rest => need e a rest

def initial (S : Set X) : Set (Packet X K) := {p | match p with
  | unit => True
  | fact x => x ∈ S
  | need _ _ _ => False}

/-- Launch an authorised instance, then consume one matching fact.
No closure test or pre-proved answer occurs in either constructor. -/
inductive Meet (R : Law X K) : Local.Law (Packet X K) where
  | launch {e} : e ∈ R → Meet R unit unit (packet e e.inputs)
  | use {e a rest} : Meet R (need e a rest) (fact a) (packet e rest)

abbrev Available (R : Law X K) (S : Set X) :=
  Local.Can (Meet R) (· ∈ initial S)

/-- A pending instance promises its conclusion conditional on *all*
remaining inputs. It never asserts any missing argument. -/
private def Holds (D : Set X) : Packet X K → Prop
  | unit => True
  | fact x => x ∈ D
  | need e a rest => (∀ y ∈ a :: rest, y ∈ D) → e.output ∈ D

private theorem packet_iff (D : Set X) (e : Step X K) (xs : List X) :
    Holds D (packet e xs) ↔ ((∀ a ∈ xs, a ∈ D) → e.output ∈ D) := by
  cases xs <;> simp [packet,Holds]

private theorem safe {p : Packet X K} (h : Available R S p) :
    Holds (closure R S) p := by
  obtain ⟨_,d⟩ := h
  induction d with
  | @input p _ hp =>
    cases p with
    | unit => trivial
    | fact => exact seed hp
    | need => exact False.elim hp
  | meet e _ _ ih jh =>
    cases e with
    | launch he => exact (packet_iff _ _ _).mpr (closed R S _ he)
    | @use e a rest =>
      apply (packet_iff _ _ _).mpr
      intro ok
      apply ih
      intro y hy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact jh
      · exact ok _ tail

private theorem finish (e : Step X K) (xs : List X)
    (start : Available R S (packet e xs))
    (ok : ∀ y ∈ xs, Available R S (fact y)) : Available R S (fact e.output) := by
  induction xs with
  | nil => exact start
  | cons a rest ih =>
    apply ih (Local.Can.meet (Meet.use (e := e) (rest := rest)) start (ok a (by simp)))
    exact fun y hy => ok y (List.mem_cons_of_mem _ hy)

/-- An arbitrary finite-premise law has a binary presentation, uniformly
in the seeds and preserving each individual output, not just existence. -/
theorem fact_iff : Available R S (fact x) ↔ x ∈ closure R S := by
  constructor
  · exact fun h => safe h
  · have h : Available R S unit := ⟨0,.input trivial⟩
    apply least (D := {a | Available R S (fact a)}) (fun _ ha => ⟨0,.input ha⟩)
    intro e he ok
    exact finish e e.inputs (Local.Can.meet (.launch he) h h) ok

theorem binary_closure_iff :
    fact x ∈ closure (binary (Meet R)) (initial S) ↔ x ∈ closure R S :=
  (binary_iff _).trans fact_iff

end Pairing
/-- Nullary and unary rules preserve binary unions of starting sets.
This remains true with arbitrarily many auxiliary materials. -/
theorem unary_union (h : ∀ e ∈ R, e.inputs.length ≤ 1) (A B : Set X) :
    closure R (A ∪ B) = closure R A ∪ closure R B := by
  apply Set.Subset.antisymm
  · refine least (Set.union_subset_union seed seed) ?_
    intro e he ok
    have len := h e he
    cases eq : e.inputs with
    | nil => exact Or.inl (closed R A e he (by simp [Enabled,eq]))
    | cons a rest =>
      rw [eq,List.length_cons] at len
      have emp : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst rest
      rcases ok a (by simp [eq]) with l | r
      · exact Or.inl (closed R A e he (by simpa [Enabled,eq]))
      · exact Or.inr (closed R B e he (by simpa [Enabled,eq]))
  · exact Set.union_subset (mono (Set.Subset.refl _) Set.subset_union_left)
      (mono (Set.Subset.refl _) Set.subset_union_right)

/-- Sharpness with independently encoded inputs and a single output
marker. An encoding or readout already performing a join is excluded. -/
theorem unary_impossible (h : ∀ e ∈ R, e.inputs.length ≤ 1)
    (A B : Set X) (left : x ∉ closure R A) (right : x ∉ closure R B) :
    x ∉ closure R (A ∪ B) := by
  rw [unary_union h]
  exact fun hx => hx.elim left right

/-- The single gate (0,1) → 2 witnesses the lower bound on arity.
The material type, initial auxiliary stock and representation are
arbitrary as long as the two inputs can be encoded independently. -/
def gate : Law Nat Unit := {⟨(),[0,1],2⟩}

theorem no_unary_gate (h : ∀ e ∈ R, e.inputs.length ≤ 1)
    (encode : Set Nat → Set X) (independent : ∀ A B, encode (A ∪ B) = encode A ∪ encode B)
    (out : X) : ¬ ∀ S, 2 ∈ closure gate S ↔ out ∈ closure R (encode S) := by
  intro faithful
  have needs (S : Set Nat) (absent : 2 ∉ S) (ready : 2 ∈ closure gate S) :
      0 ∈ S ∧ 1 ∈ S := by
    by_contra miss
    refine absent (least (R := gate) (Set.Subset.refl S) ?_ ready)
    intro e he ok
    have : e = ⟨(),[0,1],2⟩ := he
    subst e
    exact (miss ⟨ok 0 (by simp),ok 1 (by simp)⟩).elim
  have both : 2 ∈ closure gate ({0} ∪ {1}) :=
    closed gate _ ⟨(),[0,1],2⟩ rfl (fun a ha => seed (by simpa [or_comm] using ha))
  have found := (faithful _).mp both
  rw [independent] at found
  apply unary_impossible h _ _ _ _ found
  · exact fun hx => (show 1 ∉ ({0} : Set Nat) by simp)
      (needs _ (by simp) ((faithful _).mpr hx)).2
  · exact fun hx => (show 0 ∉ ({1} : Set Nat) by simp)
      (needs _ (by simp) ((faithful _).mpr hx)).1

end Ipse.Generation
