import FiniteLayers

/-! No goal, proof oracle, resource bound or ordering preference enters the
law. A finite observation is an exact prefix. The union over all prefixes
is the object being implemented. -/
namespace Ipse.L2
open Calculus Calculus.Term Calculus.Judgment Generation Generation.Pairing ProofSpace

deriving instance DecidableEq for Term, Decl, Judgment, Step, Packet
instance (k : Term) : Decidable (level k) := by unfold level; infer_instance

/-- Only syntax is indexed. None of these instructions accepts proofs,
side conditions or a flag asserting that a premise is known. -/
inductive Instruction where
  | declare (s : Sig) (a : Term) (k : Term)
  | define (s : Sig) (a : Term) (t : Term) (k : Term)
  | root (s : Sig)
  | bind (s : Sig) (g : Ctx) (a : Term)
  | refl (s : Sig) (a : Term)
  | sym (s : Sig) (a : Term) (b : Term)
  | trans (s : Sig) (a : Term) (b : Term) (c : Term)
  | beta (s : Sig) (a : Term) (t : Term) (u : Term)
  | delta (s : Sig) (i : Nat) (a : Term) (t : Term)
  | underPi (s : Sig) (a : Term) (b : Term) (t : Term) (u : Term)
  | underLam (s : Sig) (a : Term) (b : Term) (t : Term) (u : Term)
  | underApp (s : Sig) (f : Term) (g : Term) (t : Term) (u : Term)
  | universeRule (s : Sig) (g : Ctx)
  | variableRule (s : Sig) (g : Ctx) (i : Nat) (a : Term)
  | constantRule (s : Sig) (g : Ctx) (i : Nat) (d : Decl)
  | form (s : Sig) (g : Ctx) (a : Term) (b : Term) (k : Term)
  | intro (s : Sig) (g : Ctx) (a : Term) (b : Term) (k : Term) (t : Term)
  | elim (s : Sig) (g : Ctx) (a : Term) (b : Term) (f : Term) (u : Term)
  | convert (s : Sig) (g : Ctx) (t : Term) (a : Term) (b : Term) (k : Term)
  | submit (s : Sig) (g : Ctx) (j : Term) (p : Term)

-- Compile the derived instance without imposing a limit on its inputs.
set_option maxHeartbeats 0 in
deriving instance Encodable for Instruction

abbrev Edge := Step Judgment Unit
abbrev Legal := {e : Edge // Rule e.inputs e.output}

private def edge {xs : List Judgment} {y : Judgment} (r : Rule xs y) : Option Legal :=
  some ⟨⟨(), xs, y⟩, r⟩

/-- Check side conditions and reconstruct the ordered premises and result
from one local rule. None of the premises is discharged here. -/
def emit : Instruction → Option Legal
  | .declare s a k =>
    if h : level k then edge (@Rule.declare s a k h) else none
  | .define s a t k =>
    if h : level k then edge (@Rule.define s a t k h) else none
  | .root s => edge (@Rule.root s)
  | .bind s g a => edge (@Rule.bind s g a)
  | .refl s a => edge (@Rule.refl s a)
  | .sym s a b => edge (@Rule.sym s a b)
  | .trans s a b c => edge (@Rule.trans s a b c)
  | .beta s a t u => edge (@Rule.beta s a t u)
  | .delta s i a t =>
    if h : s[i]? = some ⟨a,some t⟩ then edge (@Rule.delta s i a t h) else none
  | .underPi s a b t u => edge (@Rule.underPi s a b t u)
  | .underLam s a b t u => edge (@Rule.underLam s a b t u)
  | .underApp s f g t u => edge (@Rule.underApp s f g t u)
  | .universeRule s g => edge (@Rule.universeRule s g)
  | .variableRule s g i a =>
    if h : g[i]? = some a then edge (@Rule.variableRule s g i a h) else none
  | .constantRule s g i d =>
    if h : s[i]? = some d then edge (@Rule.constantRule s g i d h) else none
  | .form s g a b k =>
    if h : level k then edge (@Rule.form s g a b k h) else none
  | .intro s g a b k t =>
    if h : level k then edge (@Rule.intro s g a b k t h) else none
  | .elim s g a b f u => edge (@Rule.elim s g a b f u)
  | .convert s g t a b k =>
    if h : level k then edge (@Rule.convert s g t a b k h) else none
  | .submit s g j p => edge (@Rule.submit s g j p)

theorem every_instance (e : Edge) (ok : Rule e.inputs e.output) :
    ∃ c, (emit c).map Subtype.val = some e := by
  obtain ⟨⟨⟩,xs,y⟩ := e
  change Rule xs y at ok
  cases ok with
  | @declare s a k h => exact ⟨.declare s a k, by simp [emit,h,edge]⟩
  | @define s a t k h => exact ⟨.define s a t k, by simp [emit,h,edge]⟩
  | @root s => exact ⟨.root s, rfl⟩
  | @bind s g a => exact ⟨.bind s g a, rfl⟩
  | @refl s a => exact ⟨.refl s a, rfl⟩
  | @sym s a b => exact ⟨.sym s a b, rfl⟩
  | @trans s a b c => exact ⟨.trans s a b c, rfl⟩
  | @beta s a t u => exact ⟨.beta s a t u, rfl⟩
  | @delta s i a t h => exact ⟨.delta s i a t, by simp [emit,h,edge]⟩
  | @underPi s a b t u => exact ⟨.underPi s a b t u, rfl⟩
  | @underLam s a b t u => exact ⟨.underLam s a b t u, rfl⟩
  | @underApp s f g t u => exact ⟨.underApp s f g t u, rfl⟩
  | @universeRule s g => exact ⟨.universeRule s g, rfl⟩
  | @variableRule s g i a h => exact ⟨.variableRule s g i a, by simp [emit,h,edge]⟩
  | @constantRule s g i d h => exact ⟨.constantRule s g i d, by simp [emit,h,edge]⟩
  | @form s g a b k h => exact ⟨.form s g a b k, by simp [emit,h,edge]⟩
  | @intro s g a b k t h => exact ⟨.intro s g a b k t, by simp [emit,h,edge]⟩
  | @elim s g a b f u => exact ⟨.elim s g a b f u, rfl⟩
  | @convert s g t a b k h => exact ⟨.convert s g t a b k, by simp [emit,h,edge]⟩
  | @submit s g j p => exact ⟨.submit s g j p, rfl⟩

def instanceAt (s : Sig) (n : Nat) : Option Edge := do
  let c ← Encodable.decode (α := Instruction) n
  let e ← emit c
  if e.val.output.signature <+: s then some e.val else none

theorem index_iff (s : Sig) (e : Edge) :
    (∃ n, instanceAt s n = some e) ↔ e ∈ law s := by
  constructor
  · rintro ⟨i,h⟩
    unfold instanceAt at h
    cases hd : Encodable.decode (α := Instruction) i with
    | none => simp [hd] at h
    | some c =>
      cases ht : emit c with
      | none => simp [hd,ht] at h
      | some x =>
        by_cases p : x.val.output.signature <+: s
        · simp [hd,ht,p] at h
          exact h ▸ (show x.val ∈ law s from ⟨p,x.property⟩)
        · simp [hd,ht,p] at h
  · rintro ⟨hp,hr⟩
    obtain ⟨c,h⟩ := every_instance e hr
    cases he : emit c with
    | none => simp [he] at h
    | some x =>
      simp [he] at h
      subst e
      exact ⟨Encodable.encode c,by simp [instanceAt, he, hp]⟩

end Ipse.L2
