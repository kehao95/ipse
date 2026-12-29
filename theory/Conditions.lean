import Generation
import History
import Mathlib.Data.Fintype.Powerset

/-! L2 (Conditions & Conflict Duality, GENERATION_CASES Props 4–6): merge-closure
feasibility, finite saturation, dual switch supports/repairs, and hitting-set
duality between minimal representation conflicts and solution cuts. -/
namespace Ipse.Conditions
open Generation
variable {X Z : Type} {S I : Set X} {R : Law X Unit} {B : Set (List X)}

/-- B enumerates forbidden simultaneous memberships. -/
def Avoids (B : Set (List X)) (I : Set X) : Prop :=
  ∀ xs ∈ B, ¬ ∀ x ∈ xs, x ∈ I

def Model (R : Law X Unit) (S : Set X) (B : Set (List X)) (I : Set X) : Prop :=
  S ⊆ I ∧ Closed R I ∧ Avoids B I

def Respects (π : X → Z) (I : Set X) : Prop :=
  ∀ x y, π x = π y → (x ∈ I ↔ y ∈ I)

def merge (π : X → Z) : Law X Unit :=
  {e | ∃ x, e.inputs = [x] ∧ π x = π e.output}

theorem merge_iff (π : X → Z) : Closed (merge π) I ↔ Respects π I := by
  have one (c : Closed (merge π) I) (x y) (eq : π x = π y) (hx : x ∈ I) : y ∈ I :=
    c ⟨(),[x],y⟩ ⟨x,rfl,eq⟩ (by simpa [Enabled])
  constructor
  · exact fun c x y eq => ⟨one c x y eq,one c y x eq.symm⟩
  · rintro h e ⟨x,inp,eq⟩ ok
    exact (h x _ eq).mp (ok x (by simp [inp]))

theorem least_model (π : X → Z) (m : Model R S B I) (p : Respects π I) :
    closure (R ∪ merge π) S ⊆ I :=
  least m.1 fun e he => he.elim (m.2.1 e) ((merge_iff π).mpr p e)

/-- The same closure is a least model on success and a forbidden
derivation on failure. This equivalence also holds with infinitely many rules. -/
theorem feasible (π : X → Z) :
    (∃ I, Model R S B I ∧ Respects π I) ↔ Avoids B (closure (R ∪ merge π) S) := by
  constructor
  · rintro ⟨I,m,p⟩ xs b xsok
    exact m.2.2 xs b (fun x hx => least_model π m p (xsok x hx))
  · exact fun ok => ⟨_,⟨seed,fun e h => closed _ _ e (Or.inl h),ok⟩,
      (merge_iff π).mp fun e h => closed _ _ e (Or.inr h)⟩

theorem saturation [Fintype X] {K : Type} (L : Law X K) (D : Set X) :
    layer L D (Fintype.card X) = closure L D := by
  classical
  let row (n : ℕ) := Finset.univ.filter (· ∈ layer L D n)
  have mem (x : X) (n : ℕ) : x ∈ row n ↔ x ∈ layer L D n := by simp [row]
  have bound (n : ℕ) : closure L D ⊆ layer L D n ∨ n ≤ (row n).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      have inc := growing L D (Nat.le_succ n)
      rcases ih with sub | low
      · exact .inl (sub.trans inc)
      by_cases back : row (n+1) ⊆ row n
      · have ok : Closed L (layer L D n) := fun e he use =>
          (mem _ _).mp (back ((mem _ _).mpr (Or.inr ⟨e,he,use,rfl⟩)))
        exact .inl ((least (growing L D (Nat.zero_le n)) ok).trans inc)
      · exact .inr (Nat.lt_of_le_of_lt low (Finset.card_lt_card ⟨fun x hx =>
          (mem _ _).mpr (inc ((mem _ _).mp hx)),back⟩))
  refine Set.Subset.antisymm (fun _ h => ⟨_,h⟩) ?_
  rcases bound (Fintype.card X) with ok | low
  · exact ok
  · have full := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) low)
    exact fun _ _ => (mem _ _).mp (by rw [full]; exact Finset.mem_univ _)

section Switches
variable {K M : Type} {P : Finset K × Finset M → Prop}

/-- Two independent switch families. Minimize one at a time, using
monotonicity only in the direction that restores omitted switches. -/
theorem support_iff (mono : Monotone P) (D : Finset K) (B : Finset M) :
    P (D,B) ↔ ∃ A C, Minimal P (A,C) ∧ A ⊆ D ∧ C ⊆ B := by
  constructor
  · intro ok
    obtain ⟨A,sub,h,ma⟩ := minimal_below (P := fun a => P (a,B)) ok
    obtain ⟨C,inc,hc,mc⟩ := minimal_below (P := fun c => P (A,c)) h
    refine ⟨A,C,⟨hc,?_⟩,sub,inc⟩
    rintro ⟨a,c⟩ yes ⟨sa,sc⟩
    exact ⟨by_contra fun ne => ma a ⟨sa,ne⟩ (mono (show (a,c) ≤ (a,B) from
      ⟨le_rfl,le_trans sc inc⟩) yes), by_contra fun ne =>
        mc c ⟨sc,ne⟩ (mono (show (a,c) ≤ (A,c) from ⟨sa,le_rfl⟩) yes)⟩
  · exact fun ⟨_,_,m,sub,inc⟩ => mono ⟨sub,inc⟩ m.1

theorem repair_iff [DecidableEq K] (mono : Monotone P) (D extra : Finset K) (B : Finset M) :
    P (D ∪ extra,B) ↔ ∃ A C, Minimal P (A,C) ∧ A \ D ⊆ extra ∧ C ⊆ B := by
  rw [support_iff mono]
  have eq (A : Finset K) : A ⊆ D ∪ extra ↔ A \ D ⊆ extra := by
    constructor
    · intro sub x hx
      obtain ⟨ha,hd⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (sub ha)).resolve_left hd
    · intro sub x hx
      exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr
        fun hd => sub (Finset.mem_sdiff.mpr ⟨hx,hd⟩))
  simp only [eq]

/-- Includes switchable prohibitions, not just positive derivations. -/
theorem conflict_mono {rules : Finset K × Finset M → Law X Unit}
    {bans : Finset K × Finset M → Set (List X)}
    (r : Monotone rules) (b : Monotone bans) (S : Set X) :
    Monotone (fun u => ¬ Avoids (bans u) (closure (rules u) S)) := by
  intro a c sub fail safe
  exact fail fun xs hx ok => safe xs (b sub hx)
    (fun x h => Generation.mono (r sub) (Set.Subset.refl _) (ok x h))

end Switches

section Pairs
variable [Fintype X]
noncomputable section
open scoped Classical

/-- Ordered pairs avoid quotient machinery. Reversing both endpoints
gives identical separation requirements. -/
def diff (π : X → Z) : Finset (X × X) :=
  Finset.univ.filter (fun p => π p.1 ≠ π p.2)

theorem mem_diff (π : X → Z) (p : X × X) : p ∈ diff π ↔ π p.1 ≠ π p.2 := by
  simp [diff]

def cuts (I : Set X) : Finset (X × X) :=
  Finset.univ.filter (fun p => ¬ (p.1 ∈ I ↔ p.2 ∈ I))

def answers (P : Set (Set X)) : Finset (Finset (X × X)) :=
  Finset.univ.filter (fun d => ∃ I ∈ P, cuts I = d)

def conflicts (P : Set (Set X)) := frontier (Hits (answers P))

theorem dual (P : Set (Set X)) :
    frontier (Hits (conflicts P)) = frontier (Delivers (answers P)) :=
  dual_twice (answers P)

theorem respects_iff (π : X → Z) : Respects π I ↔ cuts I ⊆ diff π := by
  constructor
  · rintro resp ⟨x,y⟩ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq =>
      (Finset.mem_filter.mp h).2 (resp x y eq)⟩
  · intro sub x y eq
    by_contra ne
    exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ (x,y),ne⟩))).2 eq

theorem representable (P : Set (Set X)) (π : X → Z) :
    (∃ I ∈ P, Respects π I) ↔ Hits (conflicts P) (diff π) := by
  rw [conflicts, dual_exact]
  constructor
  · rintro ⟨I,h,ok⟩
    exact ⟨cuts I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,I,h,rfl⟩,
      (respects_iff π).mp ok⟩
  · rintro ⟨d,hd,sub⟩
    obtain ⟨I,h,rfl⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨I,h,(respects_iff π).mpr sub⟩

theorem generate_or_exclude (π : X → Z) :
    Avoids B (closure (R ∪ merge π) S) ↔ Hits (conflicts {I | Model R S B I}) (diff π) :=
  (feasible π).symm.trans (representable {I | Model R S B I} π)

end
end Pairs
end Ipse.Conditions
