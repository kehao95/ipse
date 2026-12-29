import FiniteLayers
import Mathlib.Computability.PartrecCode

/-! Pure L2. A book supplies raw one-step instances, never a deduction oracle.
    One reusable seed per book. A completed clause is the only fact.
    A book may share the network with any set of other books. -/
namespace Ipse.Universal
open Generation

variable {C X : Type}
abbrev Offers (C X : Type) := C → ℕ → Option (Step X Unit)
def rules (E : Offers C X) (c : C) : Law X Unit := {e | ∃ i, E c i = some e}

inductive Cell (C X : Type) where
  | page (c : C) (i : ℕ)
  | clause (c : C) (pending : List X) (out : X)

open Cell

def seeds (B : Set C) : Set (Cell C X) := (fun c => page c 0) '' B

inductive Act (E : Offers C X) : Local.Law (Cell C X) where
  | next {c i} : Act E (page c i) (page c 0) (page c (i+1))
  | read {c i e} : E c i = some e →
      Act E (page c i) (page c 1) (clause c e.inputs e.output)
  | use {c a xs y} :
      Act E (clause c (a::xs) y) (clause c [] a) (clause c xs y)

variable {E : Offers C X} {B : Set C} {c : C} {x : X}

theorem functional : Indexed.Functional (Act E) := by
  intro a b d f h k
  cases h with
  | next => cases k; rfl
  | read h =>
    cases k with
    | read k => rw [Option.some.inj (h.symm.trans k)]
  | use => cases k; rfl

def stage (E : Offers C X) (B : Set C) (n : ℕ) :=
  layer (binary (Act E)) (seeds B) n

theorem finite (h : B.Finite) (n : ℕ) : (stage E B n).Finite :=
  Indexed.finite_layer functional (h.image _) n

abbrev Reached (E : Offers C X) (B : Set C) :=
  Local.Can (Act E) (· ∈ seeds B)

private theorem pages (h : c ∈ B) (n : ℕ) : Reached E B (page c n) := by
  have zero : Reached E B (page c 0) := ⟨0,.input ⟨_,h,rfl⟩⟩
  induction n with
  | zero => exact zero
  | succ n ih => exact Local.Can.meet .next ih zero

private def Sound (E : Offers C X) (B : Set C) : Cell C X → Prop
  | page b _ => b ∈ B
  | clause b xs y => b ∈ B ∧
      ((∀ a ∈ xs, a ∈ closure (rules E b) ∅) → y ∈ closure (rules E b) ∅)

private theorem sound {z} (h : Reached E B z) : Sound E B z := by
  obtain ⟨_,d⟩ := h
  induction d with
  | input h => obtain ⟨_,hb,rfl⟩ := h; exact hb
  | meet r _ _ l k =>
    cases r with
    | next => exact l
    | read he => exact ⟨l,closed _ _ _ ⟨_,he⟩⟩
    | use =>
      simp only [Sound] at l k ⊢
      refine ⟨l.1,fun h => l.2 ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact k.2 (by simp)
      · exact h _ tail

private theorem finish (xs : List X) (h : Reached E B (clause c xs x))
    (ok : ∀ a ∈ xs, Reached E B (clause c [] a)) : Reached E B (clause c [] x) := by
  induction xs with
  | nil => exact h
  | cons a ys ih =>
    apply ih (Local.Can.meet .use h (ok a (by simp)))
    exact fun y hy => ok y (List.mem_cons_of_mem _ hy)

/-- No extra inferences from neighbouring theories, including untrusted ones. -/
theorem exact_space :
    (∃ n, clause c [] x ∈ stage E B n) ↔ c ∈ B ∧ x ∈ closure (rules E c) ∅ := by
  change _ ∈ closure (binary (Act E)) (seeds B) ↔ _
  rw [binary_iff]
  constructor
  · intro h
    have s := sound h
    exact ⟨s.1,s.2 (by simp)⟩
  · rintro ⟨hb,hx⟩
    refine least (D := {a | Reached E B (clause c [] a)}) (Set.empty_subset _) ?_ hx
    rintro e ⟨i,hi⟩ ok
    exact finish e.inputs (Local.Can.meet (.read hi) (pages hb i) (pages hb 1)) ok

theorem single :
    (∃ n, clause c [] x ∈ stage E {c} n) ↔ x ∈ closure (rules E c) ∅ :=
  exact_space.trans (and_iff_right rfl)

end Ipse.Universal

namespace Ipse.Universal
open Generation Nat.Partrec Cell

/-- One fixed interpreter for all effectively presented one-step laws on
    natural number names. An axiom is an instance with zero premises.
    The code only needs to halt on allowed raw instances. -/
def machine : Offers Code ℕ := fun c i => do
  let e : Step ℕ Unit ← Encodable.decode i.unpair.1
  let _ ← Code.evaln i.unpair.2 c (Encodable.encode e)
  return e

def Presents (c : Code) (R : Law ℕ Unit) : Prop :=
  ∀ e, e ∈ R ↔ (c.eval (Encodable.encode e)).Dom

theorem presented {c R} (h : Presents c R) : rules machine c = R := by
  ext e
  rw [h e, Part.dom_iff_mem]
  change (∃ i, machine c i = some e) ↔ _
  simp only [machine,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨i,_,_,y,hy,rfl⟩
    exact ⟨y,Code.evaln_sound hy⟩
  · rintro ⟨y,hy⟩
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hy
    refine ⟨Nat.pair (Encodable.encode e) t,e,?_,y,?_,rfl⟩
    · rw [Nat.unpair_pair]; exact Encodable.encodek _
    · rw [Nat.unpair_pair]; exact ht

theorem universal {c R} (h : Presents c R) (B : Set Code) (a : ℕ) :
    (∃ n, clause c [] a ∈ stage machine B n) ↔ c ∈ B ∧ a ∈ closure R ∅ := by
  rw [exact_space,presented h]

/-- A single law suffices for *all* recursively enumerable raw laws. -/
theorem effective {R : Law ℕ Unit} {f : ℕ →. ℕ} (comp : Nat.Partrec f)
    (raw : ∀ e, e ∈ R ↔ (f (Encodable.encode e)).Dom) :
    ∃ c : Code, ∀ a, (∃ n, clause c [] a ∈ stage machine {c} n) ↔ a ∈ closure R ∅ := by
  obtain ⟨c,h⟩ := Code.exists_code.mp comp
  have pc : Presents c R := by unfold Presents; rw [h]; exact raw
  exact ⟨c,fun a => (universal pc {c} a).trans (and_iff_right rfl)⟩

/-- Even allowing noncomputable dynamics, a countable family of
    finite descriptions cannot cover all abstract positive laws. -/
theorem limit (out : ℕ → Set ℕ) :
    ∃ R : Law ℕ Unit, ∀ c, out c ≠ closure R ∅ := by
  let S := {a | a ∉ out a}
  let R : Law ℕ Unit := {e | e.inputs = [] ∧ e.output ∈ S}
  have eq : closure R ∅ = S := by
    apply Set.Subset.antisymm
    · exact least (Set.empty_subset _) fun _ h _ => h.2
    · intro a ha
      exact closed R ∅ ⟨(),[],a⟩ ⟨rfl,ha⟩ (by simp [Enabled])
  refine ⟨R,fun c e => ?_⟩
  have loop : c ∈ out c ↔ c ∉ out c := Set.ext_iff.mp (e.trans eq) c
  exact not_iff_self loop.symm

end Ipse.Universal
