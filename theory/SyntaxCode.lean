import Calculus
import Mathlib.Computability.PartrecCode

/-! An effective numbering of the actual syntax, independent of derivability.
    The two sorts get 0 and 1. Remaining numbers store a tag modulo 5
    and either an index or the pair of the two smaller subtree codes. -/
namespace Ipse.Calculus
namespace Term

def number : Term → ℕ
  | .type => 0
  | .kind => 1
  | .var i => 5*i + 2
  | .con i => 5*i + 3
  | .pi a b => 5*Nat.pair a.number b.number + 4
  | .lam a b => 5*Nat.pair a.number b.number + 5
  | .app a b => 5*Nat.pair a.number b.number + 6

def read : ℕ → Term
  | 0 => .type
  | 1 => .kind
  | n+2 =>
    let p := n / 5
    have l : p.unpair.1 < n+2 := lt_of_le_of_lt p.unpair_left_le (by unfold p; omega)
    have r : p.unpair.2 < n+2 := lt_of_le_of_lt p.unpair_right_le (by unfold p; omega)
    match n % 5 with
    | 0 => .var p
    | 1 => .con p
    | 2 => .pi (read p.unpair.1) (read p.unpair.2)
    | 3 => .lam (read p.unpair.1) (read p.unpair.2)
    | _ => .app (read p.unpair.1) (read p.unpair.2)

theorem read_number (t : Term) : read t.number = t := by
  induction t <;> simp only [number] <;> rw [read]
  all_goals simp [Nat.mul_add_div, Nat.unpair_pair, *]

theorem number_read (n : ℕ) : (read n).number = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => rw [read]; rfl
    | n+2 =>
      have l := ih (n / 5).unpair.1 (lt_of_le_of_lt (Nat.unpair_left_le _) (by omega))
      have r := ih (n / 5).unpair.2 (lt_of_le_of_lt (Nat.unpair_right_le _) (by omega))
      rw [read]
      have cases5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases cases5 with h|h|h|h|h <;> simp [h,number,l,r] <;> omega

instance : Denumerable Term := .mk' ⟨number,read,read_number,number_read⟩
end Term

def declEquiv : Decl ≃ Term × Option Term :=
  ⟨fun d => (d.ty,d.body),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Primcodable Decl := .ofEquiv _ declEquiv

abbrev Shape := Unit ⊕ Ctx ⊕ (Term × Term) ⊕ (Ctx × Term × Term) ⊕ (Ctx × Term × Term)
open Sum Judgment

def judgmentEquiv : Judgment ≃ Sig × Shape where
  toFun
    | .valid s => (s, inl ())
    | .context s g => (s, inr (inl g))
    | .equal s a b => (s, inr (inr (inl (a,b))))
    | .has s g t a => (s, inr (inr (inr (inl (g,t,a)))))
    | .answer s g p j => (s, inr (inr (inr (inr (g,p,j)))))
  invFun
    | (s,inl _) => valid s
    | (s,inr (inl g)) => context s g
    | (s,inr (inr (inl (a,b)))) => equal s a b
    | (s,inr (inr (inr (inl (g,t,a))))) => has s g t a
    | (s,inr (inr (inr (inr (g,p,j))))) => answer s g p j
  left_inv := by intro q; cases q <;> rfl
  right_inv := by rintro ⟨s, _|_|_|_|_⟩ <;> rfl

instance : Primcodable Judgment := .ofEquiv _ judgmentEquiv

end Ipse.Calculus
