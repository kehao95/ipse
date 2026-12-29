import Network
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Inside and outside costs count occurrences. Shared costs count identities.
The cut has a specific judgment p, including its binding and environment. -/

namespace Horos.Rules
variable {J U : Type} (R : Rules J U) (D : Finset U) (p : J)

/-- A proof tree with exactly one occurrence of p left unpaid. -/
inductive Context : J → ℕ → Prop where
  | hole : Context p 0
  | left {a b j k c d} : R.join a b j k → Context a c → R.Tree D b d →
      Context j (c + d + k)
  | right {a b j k c d} : R.join a b j k → R.Tree D a c → Context b d →
      Context j (c + d + k)

/-- A full proof with a distinguished occurrence of p. -/
inductive Via : J → ℕ → Prop where
  | mark {c} : R.Tree D p c → Via p c
  | left {a b j k c d} : R.join a b j k → Via a c → R.Tree D b d → Via j (c + d + k)
  | right {a b j k c d} : R.join a b j k → R.Tree D a c → Via b d → Via j (c + d + k)

variable {R D p} {j : J} {c d n : ℕ}

theorem Via.forget (h : R.Via D p j n) : R.Tree D j n := by
  induction h with
  | mark t => exact t
  | left r _ t ih => exact .join r ih t
  | right r t _ ih => exact .join r t ih

theorem plug (t : R.Tree D p c) (h : R.Context D p j d) : R.Via D p j (c+d) := by
  induction h with
  | hole => exact .mark t
  | left r _ u ih =>
    have v := Via.left r ih u
    simpa only [add_assoc] using v
  | @right a b j k e f r u _ ih =>
    rw [show c + (e + f + k) = e + (c + f) + k by omega]
    exact .right r u ih

theorem cut_iff :
    R.Via D p j n ↔ ∃ a b, R.Tree D p a ∧ R.Context D p j b ∧ a + b = n := by
  constructor
  · intro h
    induction h with
    | mark t => exact ⟨_, 0, t, .hole, rfl⟩
    | left r _ t ih =>
      obtain ⟨a,b,u,v,e⟩ := ih
      exact ⟨a,_,u,.left r v t, by omega⟩
    | right r t _ ih =>
      obtain ⟨a,b,u,v,e⟩ := ih
      exact ⟨a,_,u,.right r t v, by omega⟩
  · rintro ⟨a,b,t,h,rfl⟩
    exact plug t h

def Cheapest (P : ℕ → Prop) (c : ℕ) := P c ∧ ∀ n, P n → c ≤ n

theorem min_via (inside : Cheapest (R.Tree D p) c) (outside : Cheapest (R.Context D p j) d) :
    Cheapest (R.Via D p j) (c+d) := by
  refine ⟨plug inside.1 outside.1, ?_⟩
  intro n h
  obtain ⟨a,b,t,u,rfl⟩ := cut_iff.mp h
  exact Nat.add_le_add (inside.2 a t) (outside.2 b u)

/-- Any supported price table closed under all local improvements is exact.
No arrival order or tie-breaking is assumed. -/
theorem settled {price : J → ℕ → Prop}
    (backed : ∀ {a x}, price a x → R.Tree D a x)
    (base : ∀ {a S x}, R.leaf a S x → S ⊆ D → ∃ y ≤ x, price a y)
    (join : ∀ {a b g k x y}, R.join a b g k → price a x → price b y →
      ∃ z ≤ x + y + k, price g z)
    (h : R.Tree D j n) : ∃ c ≤ n, price j c ∧ R.Tree D j c := by
  induction h with
  | leaf r s =>
    obtain ⟨_,l,h⟩ := base r s
    exact ⟨_,l,h,backed h⟩
  | join r _ _ il ir =>
    obtain ⟨x,hx,l,_⟩ := il
    obtain ⟨y,hy,t,_⟩ := ir
    obtain ⟨z,hz,q⟩ := join r l t
    exact ⟨z,by omega,q,backed q⟩

/-- Even after a future extension W, a support can be replaced by a minimal one
when each identity has a fixed nonnegative price and shared items are paid once. -/
theorem shared_pruning [DecidableEq U] [Fintype U] (w : U → ℕ) (W : Finset U)
    (h : R.Reach D j) :
    ∃ S ∈ R.routes j, S ⊆ D ∧ (∑ x ∈ S ∪ W, w x) ≤ ∑ x ∈ D ∪ W, w x := by
  obtain ⟨S, mem, sub⟩ := routes_exact.mpr h
  exact ⟨S, mem, sub, Finset.sum_le_sum_of_subset
    (Finset.union_subset_union sub (Finset.Subset.refl W))⟩

end Horos.Rules
