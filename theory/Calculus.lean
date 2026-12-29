/-! A declarative presentation of SPEC ``1–2 for the L2 coverage theorem.
Global names are stable positions in an ordered signature. Local variables
are de Bruijn indices, nearest binder first. No proof search or evaluator. -/
namespace Ipse.Calculus

inductive Term where
  | var (index : Nat)
  | con (index : Nat)
  | type
  | kind
  | pi (domain body : Term)
  | lam (domain body : Term)
  | app (fn arg : Term)

namespace Term

def level (s : Term) : Prop := s = type ∨ s = kind

def lift (n cut : Nat) : Term → Term
  | var i => var (if i < cut then i else i+n)
  | pi a t => pi (lift n cut a) (lift n (cut+1) t)
  | lam a t => lam (lift n cut a) (lift n (cut+1) t)
  | app f u => app (lift n cut f) (lift n cut u)
  | t => t

/-- Remove one binder, raising the argument under intervening binders.
The domain annotation is outside its own binder. -/
def plug (u : Term) (cut : Nat) : Term → Term
  | var i =>
    if i < cut then var i else if i = cut then lift cut 0 u else var (i-1)
  | pi a t => pi (plug u cut a) (plug u (cut+1) t)
  | lam a t => lam (plug u cut a) (plug u (cut+1) t)
  | app f v => app (plug u cut f) (plug u cut v)
  | t => t

end Term

structure Decl where
  ty : Term
  body : Option Term

abbrev Sig := List Decl
abbrev Ctx := List Term

/-- The equation judgment is auxiliary syntax. It is not evidence of
typing either endpoint. Only `convert` can use it for typing. -/
inductive Judgment where
  | valid (s : Sig)
  | context (s : Sig) (g : Ctx)
  | equal (s : Sig) (a b : Term)
  | has (s : Sig) (g : Ctx) (t a : Term)
  | answer (s : Sig) (g : Ctx) (p j : Term)

def Judgment.signature : Judgment → Sig
  | valid s | context s _ | equal s _ _ | has s _ _ _ | answer s _ _ _ => s

open Judgment Term

/-- L1 derivations. The signature prefix is checked before it can grow.
The target and the submitted term are distinct premises of `submit`. -/
inductive Derives : Judgment → Prop where
  | empty : Derives (valid [])
  | declare {s a k} : Derives (has s [] a k) → level k →
      Derives (valid (s ++ [⟨a,none⟩]))
  | define {s a k t} : Derives (has s [] a k) → level k → Derives (has s [] t a) →
      Derives (valid (s ++ [⟨a,some t⟩]))
  | root {s} : Derives (valid s) → Derives (context s [])
  | bind {s g a} : Derives (has s g a type) → Derives (context s (a :: g))
  -- Alpha is equality of indices. No eta or object-theory equations.
  | refl {s a} : Derives (valid s) → Derives (equal s a a)
  | sym {s a b} : Derives (equal s a b) → Derives (equal s b a)
  | trans {s a b c} : Derives (equal s a b) → Derives (equal s b c) → Derives (equal s a c)
  | beta {s a t u} : Derives (valid s) →
      Derives (equal s (app (lam a t) u) (plug u 0 t))
  | delta {s i a t} : Derives (valid s) → s[i]? = some ⟨a,some t⟩ →
      Derives (equal s (con i) t)
  | underPi {s a b t u} : Derives (equal s a b) → Derives (equal s t u) →
      Derives (equal s (pi a t) (pi b u))
  | underLam {s a b t u} : Derives (equal s a b) → Derives (equal s t u) →
      Derives (equal s (lam a t) (lam b u))
  | underApp {s f g t u} : Derives (equal s f g) → Derives (equal s t u) →
      Derives (equal s (app f t) (app g u))
  -- The six typing rules of SPEC `2.2, with lookup split into two cases.
  | universeRule {s g} : Derives (context s g) → Derives (has s g type kind)
  | variableRule {s g i a} : Derives (context s g) → g[i]? = some a →
      Derives (has s g (var i) (lift (i+1) 0 a))
  | constantRule {s g i d} : Derives (context s g) → s[i]? = some d →
      Derives (has s g (con i) d.ty)
  | form {s g a b k} : Derives (has s g a type) → Derives (has s (a::g) b k) →
      level k → Derives (has s g (pi a b) k)
  | intro {s g a b k t} : Derives (has s g (pi a b) k) → level k →
      Derives (has s (a::g) t b) → Derives (has s g (lam a t) (pi a b))
  | elim {s g a b f u} : Derives (has s g f (pi a b)) → Derives (has s g u a) →
      Derives (has s g (app f u) (plug u 0 b))
  | convert {s g t a b k} : Derives (has s g t a) → Derives (has s g b k) →
      level k → Derives (equal s a b) → Derives (has s g t b)
  | submit {s g j p} : Derives (has s g j type) → Derives (has s g p j) →
      Derives (answer s g p j)

def Provable (s : Sig) (g : Ctx) (j : Term) := ∃ p, Derives (answer s g p j)

theorem provable_iff {s g j} :
    Provable s g j ↔ Derives (has s g j type) ∧ ∃ p, Derives (has s g p j) := by
  constructor
  · rintro ⟨p,h⟩
    cases h with
    | submit target term => exact ⟨target,p,term⟩
  · rintro ⟨target,p,term⟩
    exact ⟨p,.submit target term⟩

end Ipse.Calculus
