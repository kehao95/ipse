import Network
/-! A finite presentation makes the reachability query decidable. Inputs are
ground rules, not arbitrary propositions or programs for enumerating terms. -/

namespace Horos

structure Table (J U : Type) where
  seeds : List (J × Finset U × ℕ)
  joins : List (J × J × J × ℕ)

namespace Table
variable {U J : Type} (T : Table J U)

def rules : Rules J U where
  leaf j S k := (j, S, k) ∈ T.seeds
  join a b j k := (a, b, j, k) ∈ T.joins

variable [DecidableEq J] [DecidableEq U]

def eval (D : Finset U) : ℕ → J → Bool
  | 0, _ => false
  | n+1, j =>
    let known := eval D n
    known j ||
      T.seeds.any (fun (v,S,_) => decide (v = j ∧ S ⊆ D)) ||
      T.joins.any (fun (a,b,v,_) => decide (v = j) && known a && known b)

theorem eval_iff (D : Finset U) (n : ℕ) (j : J) :
    T.eval D n j = true ↔ T.rules.layer D n j := by
  induction n generalizing j with
  | zero => simp [eval, Rules.layer]
  | succ n ih =>
    rw [eval, Rules.layer]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ((old | ⟨⟨v,S,k⟩, h, rfl, s⟩) | ⟨⟨a,b,v,k⟩, h, ⟨rfl, l⟩, r⟩)
      · exact .inl old
      · exact .inr (.inl ⟨S,k,h,s⟩)
      · exact .inr (.inr ⟨a,b,k,h,l,r⟩)
    · rintro (old | ⟨S,k,h,s⟩ | ⟨a,b,k,h,l,r⟩)
      · exact .inl (.inl old)
      · exact .inl (.inr ⟨(j,S,k),h,rfl,s⟩)
      · exact .inr ⟨(a,b,j,k),h,⟨rfl,l⟩,r⟩

variable [Fintype J]

def ask (j : J) (D : Finset U) : Bool := T.eval D (Fintype.card J) j

theorem correct (j : J) (D : Finset U) : T.ask j D = true ↔ T.rules.Reach D j :=
  (eval_iff T D _ j).trans (Rules.saturation _ _ _)

end Table
end Horos
