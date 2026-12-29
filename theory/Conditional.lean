import Universal
import Mathlib.Tactic.DeriveEncodable

/-! Conditional results as material. A list A is a hypothetical supply
    of complete, scoped judgments, not an LF context of free variables.
    Each use of (A,x) must still supply every entry of A in its caller. -/
namespace Ipse.Universal.Conditional
open Generation Cell

variable {C X : Type} [Encodable X]

abbrev Sequent (X : Type) := List X × X
def stock (A : List X) : Set X := {a | a ∈ A}
def inScope (A : List X) (xs : List X) : List (Sequent X) := xs.map (fun x => (A,x))

/-- A temporary assumption, an original inference under assumptions,
    or an application of a result whose derivation is still required. -/
inductive Request (X : Type) where
  | assume (A : List X) (i : ℕ)
  | lift (A : List X) (i : ℕ)
  | apply (A D : List X) (x : X)
  deriving Encodable

def propose (E : Offers C X) (c : C) : Request X → Option (Step (Sequent X) Unit)
  | .assume A i => (A[i]?).map (fun a => ⟨(),[],(A,a)⟩)
  | .lift A i => (E c i).map (fun e => ⟨(),inScope A e.inputs,(A,e.output)⟩)
  | .apply A D x => some ⟨(),(D,x) :: inScope A D,(A,x)⟩

def extend (E : Offers C X) : Offers C (Sequent X) :=
  fun c i => (Encodable.decode i).bind (propose E c)

variable {E : Offers C X} {c : C} {x : X} {A : List X}

omit [Encodable X] in
private theorem scope {R : Law X Unit} {ys : List X}
    (h : ∀ p ∈ inScope A ys, p.2 ∈ closure R (stock p.1)) :
    ∀ y ∈ ys, y ∈ closure R (stock A) :=
  fun y hy => h _ (List.mem_map.mpr ⟨y,hy,rfl⟩)

private theorem safe :
    closure (rules (extend E) c) ∅ ⊆ {p | p.2 ∈ closure (rules E c) (stock p.1)} := by
  refine least (Set.empty_subset _) ?_
  rintro e ⟨i,hi⟩ en
  obtain ⟨d,_,hd⟩ := Option.bind_eq_some_iff.mp hi
  cases d with
  | assume A k =>
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact seed (List.mem_of_getElem? ha)
  | lift A k =>
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact closed _ _ e ⟨k,he⟩ (scope en)
  | apply A D x =>
    cases hd
    have himp : x ∈ closure (rules E c) (stock D) := en (D,x) (List.mem_cons_self ..)
    have hargs : stock D ⊆ closure (rules E c) (stock A) :=
      scope fun _ h => en _ (List.mem_cons_of_mem _ h)
    exact least hargs (closed _ _) himp

private theorem fire (d : Request X) (e : Step (Sequent X) Unit)
    (hd : propose E c d = some e) (ok : Enabled e (closure (rules (extend E) c) ∅)) :
    e.output ∈ closure (rules (extend E) c) ∅ :=
  closed _ _ e ⟨Encodable.encode d,by simp [extend,Encodable.encodek,hd]⟩ ok

theorem conditional_iff :
    (A,x) ∈ closure (rules (extend E) c) ∅ ↔ x ∈ closure (rules E c) (stock A) := by
  refine ⟨fun h => safe h,?_⟩
  intro h
  refine least (D := {a | (A,a) ∈ closure (rules (extend E) c) ∅}) ?_ ?_ h
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    exact fire (.assume A i) ⟨(),[],(A,a)⟩ (by simp [propose,hi]) (by simp [Enabled])
  · rintro e ⟨i,hi⟩ en
    apply fire (.lift A i) ⟨(),inScope A e.inputs,(A,e.output)⟩ (by simp [propose,hi])
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact en a ha

/-- Exact criterion for a new rule, uniformly in every future supply S. -/
theorem reusable_iff :
    (∃ n, clause c [] (A,x) ∈ stage (extend E) {c} n) ↔
    ∀ S : Set X, stock A ⊆ closure (rules E c) S → x ∈ closure (rules E c) S := by
  rw [single,conditional_iff]
  exact ⟨fun proof S h => least h (closed _ _) proof,fun app => app _ seed⟩

theorem conservative (B : Set C) :
    (∃ n, clause c [] (([] : List X),x) ∈ stage (extend E) B n) ↔
    (∃ n, clause c [] x ∈ stage E B n) := by
  rw [exact_space,exact_space,conditional_iff]
  simp [stock]

/-- A proved conditional can immediately be used inside another scope.
    The caller does not need the original instance from which it arose. -/
theorem use_result {D : List X}
    (h : (D,x) ∈ closure (rules (extend E) c) ∅)
    (args : ∀ a ∈ D, (A,a) ∈ closure (rules (extend E) c) ∅) :
    (A,x) ∈ closure (rules (extend E) c) ∅ := by
  apply fire (.apply A D x) ⟨(),(D,x) :: inScope A D,(A,x)⟩ rfl
  intro p hp
  rcases List.mem_cons.mp hp with rfl | tail
  · exact h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp tail
    exact args a ha

end Ipse.Universal.Conditional

namespace Ipse.Universal.Conditional
open Generation Cell Nat.Partrec

/-- Every book has its own hypothetical subderivations in the common network. -/
theorem universal_conditionals {c R} (h : Presents c R)
    (B : Set Code) (A : List ℕ) (x : ℕ) :
    (∃ n, clause c [] (A,x) ∈ stage (extend machine) B n) ↔
      c ∈ B ∧ x ∈ closure R (stock A) := by
  rw [exact_space,conditional_iff,presented h]

section Example
private def chain : Offers Unit ℕ
  | (), 0 => some ⟨(),[0],1⟩
  | (), 1 => some ⟨(),[1],2⟩
  | (), _ => none

/-- No facts. Only 0 ⇒ 1 and 1 ⇒ 2 are supplied. -/
theorem chain_example :
    ⟨(),[0],2⟩ ∉ rules chain () ∧
    (∃ n, clause () [] ([0],2) ∈ stage (extend chain) {()} n) ∧
    ¬ (∃ n, clause () [] ([],2) ∈ stage (extend chain) {()} n) := by
  rw [single,conditional_iff,single,conditional_iff]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,h⟩
    match i with
    | 0 | 1 | _+2 => simp [chain] at h
  · have one : 1 ∈ closure (rules chain ()) (stock [0]) :=
      closed _ _ ⟨(),[0],1⟩ ⟨0,rfl⟩ (by simp [Enabled]; exact seed (by simp [stock]))
    exact closed _ _ ⟨(),[1],2⟩ ⟨1,rfl⟩ (by simpa [Enabled] using one)
  · have emp : Closed (rules chain ()) ∅ := by
      rintro e ⟨i,hi⟩ en
      match i with
      | 0 | 1 => simp [chain] at hi; cases hi; simp [Enabled] at en
      | _+2 => simp [chain] at hi
    exact fun h => least (by simp [stock]) emp h

end Example
end Ipse.Universal.Conditional
