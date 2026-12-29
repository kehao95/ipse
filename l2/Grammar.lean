import Layers

/-! The cost of a spelling counts occurrences of app, pi and lam. This
is not derivation depth. No case of this grammar consults a goal. -/
namespace Ipse.L2

open Calculus Calculus.Term Calculus.Judgment

inductive Generated (c : Nat) : Nat → Nat → Term → Prop where
  | var {m i} : i < m → Generated c m 0 (.var i)
  | con {m i} : i < c → Generated c m 0 (.con i)
  | type {m} : Generated c m 0 .type
  | kind {m} : Generated c m 0 .kind
  | app {m i j f a} : Generated c m i f → Generated c m j a →
      Generated c m (i+j+1) (.app f a)
  | pi {m i j a b} : Generated c m i a → Generated c (m+1) j b →
      Generated c m (i+j+1) (.pi a b)
  | lam {m i j a b} : Generated c m i a → Generated c (m+1) j b →
      Generated c m (i+j+1) (.lam a b)

private def spelled : Judgment → Prop
  | has s g t _ | answer s g t _ => ∃ n, Generated s.length g.length n t
  | _ => True

private theorem spelled_of {q : Judgment} (d : Derives q) : spelled q := by
  induction d with
  | universeRule => exact ⟨0,.type⟩
  | variableRule _ lookup => exact ⟨0,.var (List.getElem?_eq_some_iff.mp lookup).choose⟩
  | constantRule _ lookup => exact ⟨0,.con (List.getElem?_eq_some_iff.mp lookup).choose⟩
  | form _ _ _ ih jh =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := jh
    exact ⟨_,.pi a b⟩
  | intro _ _ _ ih jh =>
    obtain ⟨_,t⟩ := ih
    obtain ⟨_,b⟩ := jh
    cases t with
    | pi a _ => exact ⟨_,.lam a b⟩
  | elim _ _ ih jh =>
    obtain ⟨_,f⟩ := ih
    obtain ⟨_,a⟩ := jh
    exact ⟨_,.app f a⟩
  | convert _ _ _ _ ih _ _ => exact ih
  | submit _ _ _ ih => exact ih
  | _ => trivial

/-- Check at the original goal only after spelling the candidate.
The two presentations need not reach the same proof at the same layer. -/
theorem grammar_iff {s : Sig} {g : Ctx} {j p : Term} :
    (∃ n, Generated s.length g.length n p ∧ Derives (answer s g p j)) ↔
    ∃ m, p ∈ answers s g j m := by
  rw [readout]
  constructor
  · exact fun ⟨_,_,d⟩ => d
  · intro d
    obtain ⟨n,h⟩ := spelled_of d
    exact ⟨n,h,d⟩

end Ipse.L2
