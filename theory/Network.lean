import Frontier
import Mathlib.Data.Fintype.Card

/-! Fixed, instantiated, positive rules. The object bindings are part of J.
A rule consumes two ordered inputs. Facts may have no external dependency.
Costs count occurrences in a tree. No assertion about the LF checker or search time. -/

namespace Horos

structure Rules (J U : Type) where
  leaf : J → Finset U → ℕ → Prop
  join : J → J → J → ℕ → Prop

namespace Rules
variable {J U : Type} (R : Rules J U) (D : Finset U)

/-- Only finite trees count. A cycle without a seed supplies no constructor. -/
inductive Tree : J → ℕ → Prop where
  | leaf {j S c} : R.leaf j S c → S ⊆ D → Tree j c
  | join {a b j k c d} : R.join a b j k → Tree a c → Tree b d → Tree j (c + d + k)

def Reach (j : J) := ∃ n, R.Tree D j n

variable {R D} {j p : J} {n : ℕ}

theorem tree_mono {E : Finset U} (sub : D ⊆ E) (h : R.Tree D j n) : R.Tree E j n := by
  induction h with
  | leaf step h => exact .leaf step (h.trans sub)
  | join step _ _ l r => exact .join step l r

theorem reachable_mono (R : Rules J U) (j : J) : Monotone (fun D => R.Reach D j) := by
  rintro D E sub ⟨n, h⟩
  exact ⟨n, tree_mono sub h⟩

/-- If every local inference can be interpreted, so can the final result.
    Interpretation is explicit. A graph edge alone never proves a domain theorem. -/
theorem Tree.sound (h : R.Tree D j n) {I : J → Prop}
    (base : ∀ {j S k}, R.leaf j S k → S ⊆ D → I j)
    (combine : ∀ {a b j k}, R.join a b j k → I a → I b → I j) : I j := by
  induction h with
  | leaf r s => exact base r s
  | join r _ _ x y => exact combine r x y

/-- Expanding a derived step preserves reachability even when its price changes. -/
theorem expand {R' : Rules J U} (base : ∀ {j S n}, R'.leaf j S n → R.Reach S j)
    (step : ∀ {a b j k E}, R'.join a b j k → R.Reach E a → R.Reach E b → R.Reach E j)
    (h : R'.Reach D j) : R.Reach D j := by
  obtain ⟨n, t⟩ := h
  exact t.sound (I := R.Reach D) (fun r s => reachable_mono _ _ s (base r)) (fun r => step r)

/-- A one-step update includes all previously justified answers. -/
def step (R : Rules J U) (D : Finset U) (old : J → Prop) (j : J) : Prop :=
  old j ∨ (∃ S k, R.leaf j S k ∧ S ⊆ D) ∨
    ∃ a b k, R.join a b j k ∧ old a ∧ old b

theorem closed : R.step D (R.Reach D) j → R.Reach D j := by
  rintro (h | ⟨_, _, r, sub⟩ | ⟨_, _, _, r, ⟨_, l⟩, _, t⟩)
  · exact h
  · exact ⟨_, .leaf r sub⟩
  · exact ⟨_, .join r l t⟩

theorem least {I : J → Prop} (cl : ∀ j, R.step D I j → I j) (h : R.Reach D j) : I j := by
  obtain ⟨n, t⟩ := h
  exact t.sound (fun r s => cl _ (.inr (.inl ⟨_, _, r, s⟩)))
    (fun r x y => cl _ (.inr (.inr ⟨_, _, _, r, x, y⟩)))

def layer (R : Rules J U) (D : Finset U) : ℕ → J → Prop
  | 0 => fun _ => False
  | n+1 => R.step D (R.layer D n)

theorem layer_sound (h : R.layer D n j) : R.Reach D j := by
  induction n generalizing j with
  | zero => exact False.elim h
  | succ n ih =>
    apply closed
    rcases h with h | h | ⟨a, b, k, r, x, y⟩
    · exact .inl (ih h)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨a, b, k, r, ih x, ih y⟩)

/-- Only the number of bound judgments matters, not the number of proof trees. -/
theorem saturation [Fintype J] (R : Rules J U) (D : Finset U) (j : J) :
    R.layer D (Fintype.card J) j ↔ R.Reach D j := by
  classical
  let row := fun n => Finset.univ.filter (R.layer D n)
  have mem (n : ℕ) (j : J) : j ∈ row n ↔ R.layer D n j := by simp [row]
  have grow (n : ℕ) : row n ⊆ row (n+1) := fun x hx =>
    (mem _ _).mpr (.inl ((mem _ _).mp hx))
  have bound (n : ℕ) : (∀ x, R.Reach D x → R.layer D n x) ∨ n ≤ (row n).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases sub : row (n+1) ⊆ row n
      · have stable (x : J) (hx : R.step D (R.layer D n) x) : R.layer D n x :=
          (mem _ _).mp (sub ((mem (n+1) x).mpr hx))
        exact .inl (fun _ h => .inl (least stable h))
      · rcases ih with done | many
        · exact .inl (fun x h => .inl (done x h))
        · exact .inr (Nat.lt_of_le_of_lt many (Finset.card_lt_card ⟨grow n, sub⟩))
  refine ⟨layer_sound, fun h => ?_⟩
  rcases bound (Fintype.card J) with done | many
  · exact done j h
  · have all := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) many)
    exact (mem _ _).mp (by rw [all]; exact Finset.mem_univ _)

noncomputable def routes [Fintype U] (R : Rules J U) (j : J) :=
  frontier (fun D => R.Reach D j)

theorem routes_exact [Fintype U] :
    Delivers (R.routes j) D ↔ R.Reach D j :=
  frontier_exact (reachable_mono R j) D

theorem blockage [Fintype U] [DecidableEq U] :
    Hits (R.routes j) Dᶜ ↔ ¬R.Reach D j := by rw [blocked_iff, routes_exact]

/-- Changing exactly one supply bit can matter precisely when a minimal route
    and a minimal blocker intersect there and nowhere else. -/
theorem critical [Fintype U] [DecidableEq U] (x : U) :
    (∃ D, ¬ R.Reach D j ∧ R.Reach (insert x D) j) ↔
    ∃ S ∈ R.routes j, ∃ T, Blocker (R.routes j) T ∧ S ∩ T = {x} := by
  rw [← pivotal_iff]
  simp only [Pivotal, routes_exact]

end Rules
end Horos
