import SyntaxCode
import ProofSpace
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Set.Finite.Lattice

/-! Finite branching for L1. Index the *syntax of a single proposed
step*, not its derivability. Each ordered pair has at most one output.
The stages of the least closure are finite, without any uniform bound
on the size of a stage or a proof. -/
namespace Ipse
open Generation

instance {X K : Type} [Primcodable X] [Primcodable K] : Primcodable (Step X K) :=
  Primcodable.ofEquiv (K × List X × X)
    ⟨fun e => (e.kind,e.inputs,e.output),fun p => ⟨p.1,p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩

namespace Indexed
open Pairing

variable {X K : Type}

def Functional (F : Local.Law X) : Prop :=
  ∀ ⦃a b c d⦄, F a b c → F a b d → c = d

theorem finite_layer {F : Local.Law X} (det : Functional F)
    {S : Set X} (fin : S.Finite) (n : ℕ) : (layer (binary F) S n).Finite := by
  induction n with
  | zero => exact fin
  | succ n ih =>
    let D := layer (binary F) S n
    have single (a b : X) : {c | F a b c}.Finite :=
      Set.Subsingleton.finite fun _ hc _ hd => det hc hd
    have step : (⋃ a ∈ D, ⋃ b ∈ D, {c | F a b c}).Finite :=
      ih.biUnion fun a _ => ih.biUnion fun b _ => single a b
    apply (ih.union step).subset
    rintro x (old | ⟨e,⟨a,b,h,rule⟩,en,rfl⟩)
    · exact Or.inl old
    · exact Or.inr (Set.mem_biUnion (en a (by simp [h]))
        (Set.mem_biUnion (en b (by simp [h])) rule))

inductive Token (X K : Type) where
  | index (n : Nat)
  | carry (p : Packet X K)

open Token

def initial (S : Set X) : Set (Token X K) :=
  {index 0} ∪ carry '' (Pairing.initial S)

variable [Encodable (Step X K)] {R : Law X K} {S : Set X}

/-- The index only nominates a raw instance. Even a decodable instance
must belong to R, and every actual premise must still be produced. -/
inductive Next (R : Law X K) : Local.Law (Token X K) where
  | succ (n) : Next R (index n) (index 0) (index (n+1))
  | launch {n e} : Encodable.decode n = some e → e ∈ R →
      Next R (index n) (carry .unit) (carry (packet e e.inputs))
  | use {e a rest} :
      Next R (carry (.need e a rest)) (carry (.fact a)) (carry (packet e rest))

theorem functional : Functional (Next R) := by
  intro a b c d left right
  cases left with
  | succ => cases right; rfl
  | use => cases right; rfl
  | launch eq _ =>
    cases right with
    | launch eq' _ => rw [Option.some.inj (eq.symm.trans eq')]

abbrev Can (R : Law X K) (S : Set X) :=
  Local.Can (Next R) (· ∈ initial S)

private theorem indices (R : Law X K) (S : Set X) (n : Nat) :
    Can R S (index n) := by
  have zero : Can R S (index 0) := ⟨0,.input (Or.inl rfl)⟩
  induction n with
  | zero => exact zero
  | succ n ih => exact Local.Can.meet (.succ n) ih zero

private def erase : Token X K → Packet X K
  | index _ => .unit
  | carry p => p

private theorem forget {x : Token X K} (h : Can R S x) : Available R S (erase x) := by
  obtain ⟨_,d⟩ := h
  induction d with
  | input hx =>
    rcases hx with rfl | ⟨_,hp,rfl⟩
    · exact ⟨0,.input trivial⟩
    · exact ⟨0,.input hp⟩
  | meet r _ _ l h =>
    cases r with
    | succ => exact ⟨0,.input trivial⟩
    | launch _ he => exact Local.Can.meet (.launch he) l h
    | use => exact Local.Can.meet .use l h

theorem indexed_iff {p : Packet X K} : Can R S (carry p) ↔ Available R S p := by
  refine ⟨fun h => forget h,?_⟩
  rintro ⟨_,d⟩
  induction d with
  | input hp => exact ⟨0,.input (Or.inr ⟨_,hp,rfl⟩)⟩
  | meet r _ _ l h =>
    cases r with
    | @launch e he =>
      exact Local.Can.meet (.launch (Encodable.encodek e) he) (indices R S _) h
    | use => exact Local.Can.meet .use l h

end Indexed

namespace ProofSpace
open Calculus Indexed

def origin : Set (Token Judgment Unit) := Indexed.initial start
def step (s : Sig) := Next (law s)
def stage (s : Sig) (n : Nat) := layer (binary (step s)) origin n

theorem three_seeds :
    origin = {.index 0, .carry .unit, .carry (.fact (.valid []))} := by
  ext x
  cases x with
  | index => simp [origin,Indexed.initial]
  | carry p =>
    cases p <;> simp [origin,Indexed.initial,Pairing.initial,start]

theorem stage_finite (s : Sig) (n : Nat) : (stage s n).Finite := by
  apply finite_layer functional
  rw [three_seeds]
  exact Set.toFinite _

theorem proof_at_finite_depth {s g p j} :
    Derives (.answer s g p j) ↔
    ∃ n, Token.carry (.fact (.answer s g p j)) ∈ stage s n := by
  change _ ↔ _ ∈ closure (binary (step s)) origin
  rw [binary_iff]
  exact evidence_iff.trans ((binary_iff _).trans indexed_iff.symm)

theorem relative_completeness {s g j} :
    Provable s g j ↔ ∃ n p, Token.carry (.fact (.answer s g p j)) ∈ stage s n := by
  simp only [Provable,proof_at_finite_depth]
  exact exists_comm

/-! Quantifier order. Even with one fixed signature and no free variables
the set of provable targets cannot be exhausted at any finite stage. -/
open Calculus.Term Calculus.Judgment

def arrows : Nat → Term
  | 0 => pi A A
  | n+1 => pi A (arrows n)

private theorem arrows_ok (n : Nat) (g : Ctx) (ctx : Derives (context atom g)) :
    Provable atom g (arrows n) := by
  induction n generalizing g with
  | zero =>
    have a : Derives (has atom g A type) := .constantRule (d := ⟨type,none⟩) ctx rfl
    have gx := Derives.bind a
    have b : Derives (has atom (A::g) A type) := .constantRule (d := ⟨type,none⟩) gx rfl
    have arrow := Derives.form a b (Or.inl rfl)
    exact ⟨_,.submit arrow (.intro arrow (Or.inl rfl) (.variableRule (a := A) gx (i := 0) rfl))⟩
  | succ n ih =>
    have a : Derives (has atom g A type) := .constantRule (d := ⟨type,none⟩) ctx rfl
    obtain ⟨body,p,term⟩ := provable_iff.mp (ih (A::g) (.bind a))
    have arrow := Derives.form a body (Or.inl rfl)
    exact ⟨_,.submit arrow (.intro arrow (Or.inl rfl) term)⟩

private def arity : Term → Nat
  | pi _ t => arity t + 1
  | _ => 0

private theorem arity_arrows (n : Nat) : arity (arrows n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [arrows,arity,ih]

/-- Any finite collection of reported targets misses a closed theorem. -/
theorem finite_misses {T : Set Term} (ht : T.Finite) :
    ∃ j, Provable atom [] j ∧ j ∉ T := by
  obtain ⟨i,miss⟩ := (ht.image (fun t => arity t - 1)).exists_notMem
  exact ⟨arrows i,arrows_ok i [] (.root atom_valid),fun h =>
    miss ⟨_,h,by simp [arity_arrows]⟩⟩

private def targetOf : Token Judgment Unit → Term
  | .carry (.fact (.answer _ _ _ j)) => j
  | _ => type

theorem no_uniform_depth (n : Nat) :
    ∃ j, Provable atom [] j ∧
      ∀ p, Token.carry (.fact (.answer atom [] p j)) ∉ stage atom n := by
  obtain ⟨j,ok,miss⟩ := finite_misses ((stage_finite atom n).image targetOf)
  exact ⟨j,ok,fun _ h => miss ⟨_,h,rfl⟩⟩

end ProofSpace
end Ipse
