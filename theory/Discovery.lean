import Mathlib.Logic.Function.Basic

/-! One conditional construction. The two problems may even have different
answer types. All dependencies on the question and its assumptions are
parameters of the predicates. This file assumes no list of candidate answers. -/
namespace Horos

structure Refinement {X Y : Type} (goal : X → Prop) (need : Y → Prop) where
  build : Y → X
  sound : ∀ y, need y → goal (build y)

namespace Refinement
variable {X Y Z : Type} {P : X → Prop} {Q : Y → Prop} {R : Z → Prop}

/-- Coverage is a separate assertion about answers, not just provability. -/
def Exact (r : Refinement P Q) := ∀ x, P x → ∃ y, Q y ∧ r.build y = x

def comp (r : Refinement P Q) (s : Refinement Q R) : Refinement P R where
  build z := r.build (s.build z)
  sound z h := r.sound _ (s.sound z h)

theorem Exact.comp {r : Refinement P Q} {s : Refinement Q R}
    (hr : r.Exact) (hs : s.Exact) : (r.comp s).Exact := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hr x hx
  obtain ⟨z, hz, rfl⟩ := hs y hy
  exact ⟨z, hz, rfl⟩

/-- A use of the answer can be carried to the new question, with all
occurrences bound to the very same reconstructed object. -/
def under (r : Refinement P Q) (use : X → Prop) :
    Refinement (fun x => P x ∧ use x) (fun y => Q y ∧ use (r.build y)) where
  build := r.build
  sound y h := ⟨r.sound y h.1, h.2⟩

/-- Exactness is precisely what licenses ruling out the original goal
after proving impossibility for *any* further requirement on that shared witness. -/
theorem exact_iff (r : Refinement P Q) :
    r.Exact ↔ ∀ use : X → Prop,
      (∃ x, P x ∧ use x) ↔ ∃ y, Q y ∧ use (r.build y) := by
  constructor
  · intro h use
    constructor
    · rintro ⟨x, hx, ok⟩
      obtain ⟨y, hy, rfl⟩ := h x hx
      exact ⟨y, hy, ok⟩
    · rintro ⟨y, hy⟩
      exact ⟨_, (r.under use).sound y hy⟩
  · intro h x hx
    exact (h (fun z => z = x)).mp ⟨x, hx, rfl⟩

end Refinement

/-! A finite record of *known* constructions, open to new types of questions.
The only unconditional input below is unit. A fact, with its justification,
can be entered as a construction from unit. -/
structure Link where
  X : Type
  Y : Type
  goal : X → Prop
  need : Y → Prop
  rule : Refinement goal need

namespace Discovery
variable {X Y : Type} {P : X → Prop} {Q : Y → Prop} {N M : List Link}

def link (r : Refinement P Q) : Link := ⟨X,Y,P,Q,r⟩
def ready (_ : Unit) : Prop := True

def fact (x : X) (h : P x) : Refinement P ready := ⟨fun _ => x, fun _ _ => h⟩

/-- The second question may depend on the answer to the first. -/
def joint {B : X → Type} (A : X → Prop) (C : ∀ x, B x → Prop) (z : Sigma B) :=
  A z.1 ∧ C z.1 z.2

/-- Finite derivations only. An unanswered question or a cycle supplies no answer. -/
inductive Offers (N : List Link) : {X : Type} → (X → Prop) → X → Prop where
  | unit : Offers N ready ()
  | apply {X Y : Type} {P : X → Prop} {Q : Y → Prop} (r : Refinement P Q)
      {y : Y} : link r ∈ N → Offers N Q y → Offers N P (r.build y)
  | both {X : Type} {B : X → Type} {A : X → Prop} {C : ∀ x, B x → Prop}
      {x : X} {y : B x} : Offers N A x → Offers N (C x) y → Offers N (joint A C) ⟨x,y⟩

theorem Offers.sound {x : X} (h : Offers N P x) : P x := by
  induction h with
  | unit => trivial
  | apply r _ _ ih => exact r.sound _ ih
  | both _ _ ha hb => exact ⟨ha,hb⟩

theorem Offers.mono {x : X} (h : Offers N P x) (sub : N ⊆ M) : Offers M P x := by
  induction h with
  | unit => exact .unit
  | apply r mem _ ih => exact .apply r (sub mem) ih
  | both _ _ ha hb => exact .both ha hb

/-- A sufficient obstruction: starting with only unit, pairing alone cannot
reach a nontrivial answer type. No enumeration of the universe is needed. -/
theorem Offers.unseeded {x : X} (h : Offers N P x)
    (blocked : ∀ e ∈ N, ¬Subsingleton e.Y) : Subsingleton X := by
  induction h with
  | unit => infer_instance
  | apply r mem _ ih => exact (blocked _ mem ih).elim
  | @both A B _ _ a b _ _ left right =>
    constructor
    rintro ⟨u, x⟩ ⟨v, y⟩
    obtain rfl := left.elim a u
    obtain rfl := left.elim a v
    rw [right.elim x y]

/-- Replay the *concrete* output if this edge is omitted. -/
def Covered (N : List Link) (r : Refinement P Q) :=
  ∀ y, Offers N Q y → Offers N P (r.build y)

/-- Test one new rule on the old answers alone. This suffices even if a future
derivation in the enlarged book would have applied the rule many times. -/
theorem covered_iff (r : Refinement P Q) :
    Covered N r ↔ ∀ {A : Type} (G : A → Prop) (x : A),
      Offers (link r :: N) G x ↔ Offers N G x := by
  constructor
  · intro cov A G x
    refine ⟨fun h => ?_, fun h => h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))⟩
    induction h with
    | unit => exact .unit
    | both _ _ ha hb => exact .both ha hb
    | apply s mem _ ih =>
      rcases List.mem_cons.mp mem with e | mem
      · unfold link at e
        cases e
        exact cov _ ih
      · exact .apply s mem ih
  · intro eq y h
    exact (eq _ _).mp (.apply r (by simp) (h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))))

/-- Discharge a temporary fact by an actual derivation in the extended book. -/
theorem Offers.discharge {x : X} {y : Y} {ok : Q y}
    (h : Offers (link (fact y ok) :: N) P x) (sub : N ⊆ M)
    (given : Offers M Q y) : Offers M P x := by
  induction h with
  | unit => exact .unit
  | both _ _ ha hb => exact .both ha hb
  | apply s mem _ ih =>
    rcases List.mem_cons.mp mem with e | mem
    · unfold link at e
      cases e
      exact given
    · exact .apply s (sub mem) ih

/-- Safe omission for every additive continuation reduces to a one-input test.
The test quantifies over *all* valid future inputs, not a finite sample. -/
theorem future_iff (r : Refinement P Q) :
    (∀ M, N ⊆ M → Covered M r) ↔
    ∀ y (ok : Q y), Offers (link (fact y ok) :: N) P (r.build y) := by
  constructor
  · intro all y ok
    exact all _ (List.subset_cons_of_subset _ (List.Subset.refl _)) y
      (.apply (fact y ok) (by simp) .unit)
  · intro test M sub y hy
    exact (test y hy.sound).discharge sub hy

/-- A composed shortcut can be forgotten in any extension retaining both factors. -/
theorem shortcut {Z : Type} {R : Z → Prop} {r : Refinement P Q} {s : Refinement Q R}
    (hr : link r ∈ N) (hs : link s ∈ N) :
    ∀ M, N ⊆ M → Covered M (r.comp s) := by
  intro M sub y hy
  exact .apply r (sub hr) (.apply s (sub hs) hy)

end Discovery
end Horos
