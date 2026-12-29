import Calculus
import Coverage

/-! A concrete L2 law for the declarative L1 calculus. The rule bodies
only inspect syntax, scope, declaration lookups and sort tags. They do
not ask whether a term has a proof. -/
namespace Ipse.ProofSpace
open Ipse.Calculus Ipse.Generation
open Judgment Term

/-- Premises are material, including all uses of definitional equality.
The same s, g, binding indices and terms occur throughout one instance. -/
inductive Rule : List Judgment → Judgment → Prop where
  | declare {s a k} : level k →
      Rule [has s [] a k] (valid (s ++ [⟨a,none⟩]))
  | define {s a t k} : level k →
      Rule [has s [] a k, has s [] t a] (valid (s ++ [⟨a,some t⟩]))
  | root {s} : Rule [valid s] (context s [])
  | bind {s g a} : Rule [has s g a type] (context s (a::g))
  | refl {s a} : Rule [valid s] (equal s a a)
  | sym {s a b} : Rule [equal s a b] (equal s b a)
  | trans {s a b c} : Rule [equal s a b, equal s b c] (equal s a c)
  | beta {s a t u} : Rule [valid s] (equal s (app (lam a t) u) (plug u 0 t))
  | delta {s : Sig} {i a t} : s[i]? = some ⟨a,some t⟩ →
      Rule [valid s] (equal s (con i) t)
  | underPi {s a b t u} : Rule [equal s a b, equal s t u] (equal s (pi a t) (pi b u))
  | underLam {s a b t u} : Rule [equal s a b, equal s t u] (equal s (lam a t) (lam b u))
  | underApp {s f g t u} : Rule [equal s f g, equal s t u] (equal s (app f t) (app g u))
  | universeRule {s g} : Rule [context s g] (has s g type kind)
  | variableRule {s} {g : Ctx} {i a} : g[i]? = some a →
      Rule [context s g] (has s g (var i) (lift (i+1) 0 a))
  | constantRule {s : Sig} {g i d} : s[i]? = some d →
      Rule [context s g] (has s g (con i) d.ty)
  | form {s g a b k} : level k →
      Rule [has s g a type, has s (a::g) b k] (has s g (pi a b) k)
  | intro {s g a b k t} : level k →
      Rule [has s g (pi a b) k, has s (a::g) t b] (has s g (lam a t) (pi a b))
  | elim {s g a b f u} :
      Rule [has s g f (pi a b), has s g u a] (has s g (app f u) (plug u 0 b))
  | convert {s g t a b k} : level k →
      Rule [has s g t a, has s g b k, equal s a b] (has s g t b)
  | submit {s g j p} : Rule [has s g j type, has s g p j] (answer s g p j)

/-- The only initial judgment validates the empty signature. A fixed
question licenses exactly the successive prefixes of its signature. -/
def start : Set Judgment := {valid []}

def law (base : Sig) : Law Judgment Unit :=
  {e | e.output.signature <+: base ∧ Rule e.inputs e.output}

abbrev Space (base : Sig) := closure (law base) start

variable {base s : Sig} {g : Ctx} {j p : Term} {q : Judgment}

private theorem Rule.sound {xs : List Judgment} (r : Rule xs q)
    (h : ∀ a ∈ xs, Derives a) : Derives q := by
  cases r <;> simp at h
  · exact .declare h ‹_›
  · exact .define h.1 ‹_› h.2
  · exact .root h
  · exact .bind h
  · exact .refl h
  · exact .sym h
  · exact .trans h.1 h.2
  · exact .beta h
  · exact .delta h ‹_›
  · exact .underPi h.1 h.2
  · exact .underLam h.1 h.2
  · exact .underApp h.1 h.2
  · exact .universeRule h
  · exact .variableRule h ‹_›
  · exact .constantRule h ‹_›
  · exact .form h.1 h.2 ‹_›
  · exact .intro h.1 ‹_› h.2
  · exact .elim h.1 h.2
  · exact .convert h.1 h.2.1 ‹_› h.2.2
  · exact .submit h.1 h.2

theorem sound (h : q ∈ Space base) : q.signature <+: base ∧ Derives q := by
  refine least (R := law base) (S := start)
    (D := {a | a.signature <+: base ∧ Derives a}) ?_ ?_ h
  · intro a ha
    have eq : a = valid [] := ha
    subst a
    exact ⟨List.nil_prefix,.empty⟩
  · intro e he ok
    exact ⟨he.1,he.2.sound fun a ha => (ok a ha).2⟩

private theorem fire {xs : List Judgment} (pref : q.signature <+: base)
    (r : Rule xs q) (haveAll : ∀ a ∈ xs, a ∈ Space base) : q ∈ Space base :=
  closed (law base) start ⟨(),xs,q⟩ ⟨pref,r⟩ haveAll

theorem complete (h : Derives q) (pref : q.signature <+: base) : q ∈ Space base := by
  induction h with
  | empty => exact seed rfl
  | declare _ k ih =>
    apply fire pref (.declare k)
    simpa using ih ((List.prefix_append _ _).trans pref)
  | define _ k _ ia it =>
    apply fire pref (.define k)
    have old := (List.prefix_append _ _).trans pref
    simpa using And.intro (ia old) (it old)
  | root _ ih => apply fire pref .root; simpa using ih pref
  | bind _ ih => apply fire pref .bind; simpa using ih pref
  | refl _ ih => apply fire pref .refl; simpa using ih pref
  | sym _ ih => apply fire pref .sym; simpa using ih pref
  | trans _ _ ia ib => apply fire pref .trans; simpa using And.intro (ia pref) (ib pref)
  | beta _ ih => apply fire pref .beta; simpa using ih pref
  | delta _ eq ih => apply fire pref (.delta eq); simpa using ih pref
  | underPi _ _ ia ib => apply fire pref .underPi; simpa using And.intro (ia pref) (ib pref)
  | underLam _ _ ia ib => apply fire pref .underLam; simpa using And.intro (ia pref) (ib pref)
  | underApp _ _ ia ib => apply fire pref .underApp; simpa using And.intro (ia pref) (ib pref)
  | universeRule _ ih => apply fire pref .universeRule; simpa using ih pref
  | variableRule _ eq ih => apply fire pref (.variableRule eq); simpa using ih pref
  | constantRule _ eq ih => apply fire pref (.constantRule eq); simpa using ih pref
  | form _ _ k ia ib => apply fire pref (.form k); simpa using And.intro (ia pref) (ib pref)
  | intro _ k _ ia ib => apply fire pref (.intro k); simpa using And.intro (ia pref) (ib pref)
  | elim _ _ ia ib => apply fire pref .elim; simpa using And.intro (ia pref) (ib pref)
  | convert _ _ k _ ia ib ic =>
    apply fire pref (.convert k)
    simpa using And.intro (ia pref) ⟨ib pref,ic pref⟩
  | submit _ _ ia ib => apply fire pref .submit; simpa using And.intro (ia pref) (ib pref)

theorem space_iff : q ∈ Space base ↔ q.signature <+: base ∧ Derives q :=
  ⟨sound,fun ⟨pref,d⟩ => complete d pref⟩

/-- The query only pattern-matches the original signature, environment
and target. There is no L1 validity predicate hidden in this readout. -/
abbrev Material := Pairing.Packet Judgment Unit
def queries (s : Sig) (g : Ctx) (j : Term) : Set Material :=
  {x | ∃ p, x = .fact (answer s g p j)}

def pairs (s : Sig) := binary (Pairing.Meet (law s))
def seeds : Set Material := Pairing.initial start

/-- Pointwise: the very same term at the very same scoped judgment. -/
theorem evidence_iff :
    Derives (answer s g p j) ↔
    Pairing.Packet.fact (answer s g p j) ∈ closure (pairs s) seeds := by
  rw [pairs,seeds,Pairing.binary_closure_iff]
  exact ⟨fun d => complete d (List.prefix_refl _),fun h => (sound h).2⟩

/-- Relative completeness and soundness without a simulation hypothesis.
The only non-auxiliary seed validates the empty signature. -/
theorem provable_iff_reaches :
    Provable s g j ↔ Reaches (pairs s) seeds (queries s g j) := by
  constructor
  · rintro ⟨p,d⟩
    exact ⟨_,⟨p,rfl⟩,evidence_iff.mp d⟩
  · rintro ⟨_,⟨p,rfl⟩,h⟩
    exact ⟨p,evidence_iff.mpr h⟩

theorem finite_proof_iff :
    Provable s g j ↔ ∃ l, Log (pairs s) seeds l ∧
      ∃ p, Pairing.Packet.fact (answer s g p j) ∈ stock seeds l := by
  rw [provable_iff_reaches,finite_iff]
  constructor
  · rintro ⟨l,h,_,⟨p,rfl⟩,hx⟩
    exact ⟨l,h,p,hx⟩
  · rintro ⟨l,h,p,hx⟩
    exact ⟨l,h,_,⟨p,rfl⟩,hx⟩

/-- Replacing the pair law. Covering its steps suffices in the forward
direction. The converse needs soundness only on the submitted answers. -/
theorem replacement_iff {K : Type} {U : Law Material K}
    (cover : Covers U (pairs s))
    (back : ∀ p, Pairing.Packet.fact (answer s g p j) ∈ closure U seeds →
      Derives (answer s g p j)) :
    Provable s g j ↔ Reaches U seeds (queries s g j) := by
  constructor
  · intro h
    obtain ⟨x,hx,mem⟩ := provable_iff_reaches.mp h
    exact ⟨x,hx,simulation_iff.mpr cover _ mem⟩
  · rintro ⟨_,⟨p,rfl⟩,mem⟩
    exact ⟨p,back p mem⟩

/-! Boundary cases. A fresh local reference participates in a proof, but
the same reference cannot itself be exported at the empty context. -/

private def Bound (g : Ctx) : Term → Prop
  | var i => i < g.length
  | _ => True

private def BoundHead : Judgment → Prop
  | has _ g t _ | answer _ g t _ => Bound g t
  | _ => True

private theorem bound (d : Derives q) : BoundHead q := by
  induction d with
  | variableRule _ eq _ => exact (List.getElem?_eq_some_iff.mp eq).choose
  | convert _ _ _ _ h _ _ => exact h
  | submit _ _ _ h => exact h
  | _ => trivial

theorem no_escape (i : Nat) :
    Pairing.Packet.fact (answer s [] (var i) j) ∉ closure (pairs s) seeds :=
  fun h => Nat.not_lt_zero _ (bound (evidence_iff.mpr h))

/-- A type A with no object constant, only its declaration. -/
def atom : Sig := [⟨type,none⟩]
abbrev A := con 0

theorem atom_valid : Derives (valid atom) :=
  .declare (s := []) (.universeRule (.root .empty)) (Or.inr rfl)

theorem identity_proof : Derives (answer atom [] (lam A (var 0)) (pi A A)) := by
  have a : Derives (has atom [] A type) :=
    .constantRule (d := ⟨type,none⟩) (.root atom_valid) rfl
  have gx := Derives.bind a
  have b : Derives (has atom [A] A type) :=
    .constantRule (d := ⟨type,none⟩) gx rfl
  have arrow := Derives.form a b (Or.inl rfl)
  exact .submit arrow (.intro arrow (Or.inl rfl) (.variableRule (a := A) gx rfl))

theorem identity_reached :
    Reaches (pairs atom) seeds (queries atom [] (pi A A)) :=
  provable_iff_reaches.mp ⟨_,identity_proof⟩

/-- Variable lookup shifts a type that mentions the previous binder.
The variable 0 has type P(1), never the captured expression P(0). -/
theorem dependent_lookup {s : Sig} {f : Term}
    (ctx : Derives (context s [app (con 1) (var 0),f])) :
    has s [app (con 1) (var 0),f] (var 0) (app (con 1) (var 1)) ∈ Space s :=
  complete (.variableRule (a := app (con 1) (var 0)) ctx rfl) (List.prefix_refl _)

theorem capture_avoided :
    plug (var 0) 0 (lam (var 0) (var 1)) = lam (var 0) (var 1) := rfl

/-- Remove only two-premise lambda introductions. In particular a
three-premise conversion remains available, as does raw beta equality. -/
def reduced (s : Sig) : Law Judgment Unit :=
  {e | e ∈ law s ∧ ∀ g a t b, e.output = has s g (lam a t) b → e.inputs.length ≠ 2}

private def NoIntro (s u : Sig) : Term → Prop
  | lam _ _ => u ≠ s
  | _ => True

private def NoLambda (s : Sig) : Judgment → Prop
  | has u _ t _ | answer u _ t _ => NoIntro s u t
  | _ => True

private theorem noLambdaClosed (s : Sig) : Closed (reduced s) {q | NoLambda s q} := by
  rintro ⟨_,xs,out⟩ ⟨⟨_,r⟩,removed⟩ ok
  change Rule xs out at r
  change ∀ a ∈ xs, NoLambda s a at ok
  change NoLambda s out
  cases r with
  | @intro u g a b k t _ =>
    intro eq
    subst u
    exact removed g a t (pi a b) rfl rfl
  | convert => have prev := ok _ (List.mem_cons_self ..); exact prev
  | submit => have prev := ok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); exact prev
  | _ => trivial

theorem identity_lost :
    answer atom [] (lam A (var 0)) (pi A A) ∉ closure (reduced atom) start := by
  have sub : start ⊆ {q | NoLambda atom q} := by
    rintro _ (rfl : _ = valid [])
    trivial
  exact fun hx => least sub (noLambdaClosed atom) hx rfl

theorem missing_intro : ¬ Covers (reduced atom) (law atom) :=
  fun h => identity_lost (simulation_iff.mpr h _ (complete identity_proof (List.prefix_refl _)))

/-- A new authorised declaration at the next position cannot appear
even if it would be well-typed in a larger signature. -/
theorem no_new_assumption (s : Sig) (d : Decl) :
    valid (s ++ [d]) ∉ Space s := by
  intro h
  have le := (sound h).1.length_le
  change (s ++ [d]).length ≤ s.length at le
  simp at le
  omega

/-- A genuine conversion, with both delta and beta required. K is a
declared definition A → Type with constant value A. For x : A we can
export x at the target K x, without making K x an axiom. -/
theorem converted_witness :
    let s := atom ++ [⟨pi A type, some (lam A A)⟩]
    Pairing.Packet.fact (answer s [A] (var 0) (app (con 1) (var 0))) ∈
      closure (pairs s) seeds := by
  let s := atom ++ [⟨pi A type, some (lam A A)⟩]
  have a : Derives (has atom [] A type) :=
    .constantRule (d := ⟨type,none⟩) (.root atom_valid) rfl
  have ctx := Derives.bind a
  have kty := Derives.form a (.universeRule ctx) (Or.inr rfl)
  have kbody : Derives (has atom [A] A type) :=
    .constantRule (d := ⟨type,none⟩) ctx rfl
  have validS : Derives (valid s) :=
    .define kty (Or.inr rfl) (.intro kty (Or.inr rfl) kbody)
  have ext : Derives (context s [A]) :=
    .bind (.constantRule (d := ⟨type,none⟩) (.root validS) rfl)
  have x : Derives (has s [A] (var 0) A) := .variableRule (a := A) ext rfl
  have k : Derives (has s [A] (con 1) (pi A type)) :=
    .constantRule (d := ⟨pi A type,some (lam A A)⟩) ext rfl
  have target : Derives (has s [A] (app (con 1) (var 0)) type) := .elim k x
  have unfoldK : Derives (equal s (con 1) (lam A A)) :=
    .delta (a := pi A type) validS rfl
  have eq : Derives (equal s (app (con 1) (var 0)) A) :=
    .trans (.underApp unfoldK (.refl validS)) (.beta validS)
  exact evidence_iff.mp (.submit target (.convert x target (Or.inl rfl) (.sym eq)))

end Ipse.ProofSpace
