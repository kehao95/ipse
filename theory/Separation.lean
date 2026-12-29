import Conditions

/-! L2 (Conflict-Driven Separation, GENERATION_CASES Prop 7): short separating
word bound, strict class refinement, termination bound from initial readings,
and equivalence between profile sufficiency and finite conflict-driven logs. -/
noncomputable section
namespace Ipse.Separation
open Conditions History
open scoped Classical
variable {X A O : Type} [Fintype X] (M : System X A O)

/-- One diagonal pair always survives. Hence a distinguishing word, if
one exists, has length strictly below the number of ordered pairs. -/
theorem short {x y : X} (h : M.profile x ≠ M.profile y) :
    ∃ w, w.length < Fintype.card (X × X) ∧ M.profile x w ≠ M.profile y w := by
  let pairs (n : ℕ) := Finset.univ.filter (fun p : X × X => M.Agree n p.1 p.2)
  have mem (n : ℕ) (a b : X) : (a,b) ∈ pairs n ↔ M.Agree n a b := by simp [pairs]
  have drop (n : ℕ) (bad : ¬ M.Stable n) : (pairs (n+1)).card < (pairs n).card := by
    apply Finset.card_lt_card
    constructor
    · rintro ⟨a,b⟩ e
      exact (mem n a b).mpr ((mem _ a b).mp e).1
    · exact fun rev => bad fun a b e => (mem _ a b).mp (rev ((mem _ a b).mpr e))
  have stop (k n : ℕ) (bound : (pairs n).card ≤ k) : ∃ i < n+k, M.Stable i := by
    induction k generalizing n with
    | zero =>
      have p : 0 < (pairs n).card := Finset.card_pos.mpr
        ⟨(x,x),(mem _ _ _).mpr ((M.agree_iff _ _ _).mpr fun _ _ => rfl)⟩
      omega
    | succ k ih =>
      by_cases s : M.Stable n
      · exact ⟨n,by omega,s⟩
      obtain ⟨i,l,t⟩ := ih (n+1) (by have := drop n s; omega)
      exact ⟨i,by omega,t⟩
  obtain ⟨i,l,s⟩ := stop _ 0 (Finset.card_le_univ _)
  have fail : ¬ ∀ w : List A, w.length ≤ i → M.profile x w = M.profile y w :=
    fun ok => h ((M.stable_iff_same s).mp ((M.agree_iff i x y).mpr ok))
  push Not at fail
  obtain ⟨w,len,ne⟩ := fail
  exact ⟨w,by omega,ne⟩

def view (T : List (List A)) (x : X) := (M.read x,T.map (M.profile x))

def classes (T : List (List A)) := (Finset.univ.image (view M T)).card

theorem classes_le (T : List (List A)) : classes M T ≤ Fintype.card X :=
  Finset.card_image_le.trans Finset.card_univ.le

variable (P : Set (Set X))

def Fits (T : List (List A)) : Prop := ∃ I ∈ P, Respects (view M T) I

def OpenConflict (T : List (List A)) (B : Finset (X × X)) : Prop :=
  B ∈ conflicts P ∧ ∀ p ∈ B, view M T p.1 = view M T p.2

def Split (T : List (List A)) (w : List A) : Prop :=
  ∃ B, OpenConflict M P T B ∧ ∃ p ∈ B, M.profile p.1 w ≠ M.profile p.2 w

def Blocked : Prop :=
  ∃ B ∈ conflicts P, ∀ p ∈ B, M.profile p.1 = M.profile p.2

theorem excluded (h : Blocked M P) : ¬ ∃ I ∈ P, Respects M.profile I := by
  obtain ⟨B,hB,all⟩ := h
  intro ok
  obtain ⟨p,hp,sep⟩ := (representable _ _).mp ok B hB
  exact (Finset.mem_filter.mp sep).2 (all p hp)

theorem next_conflict {T : List (List A)} (fail : ¬ Fits M P T) :
    ∃ B, OpenConflict M P T B := by
  have bad : ¬ Hits (conflicts P) (diff (view M T)) :=
    fun ok => fail ((representable P _).mpr ok)
  unfold Hits at bad
  push Not at bad
  obtain ⟨B,hB,same⟩ := bad
  exact ⟨B,hB,fun p h => by_contra fun ne =>
    same p h ((mem_diff _ _).mpr ne)⟩

/-- Any outstanding conflict can be used, even if a different conflict
will eventually witness impossibility. -/
theorem resolve {T : List (List A)} {B : Finset (X × X)} (c : OpenConflict M P T B) :
    Blocked M P ∨ ∃ p ∈ B, ∃ w, w.length < Fintype.card (X × X) ∧
      M.profile p.1 w ≠ M.profile p.2 w := by
  by_cases h : ∀ p ∈ B, M.profile p.1 = M.profile p.2
  · exact .inl ⟨B,c.1,h⟩
  push Not at h
  obtain ⟨p,hp,ne⟩ := h
  exact .inr ⟨p,hp,short M ne⟩

theorem increase {T : List (List A)} {w : List A} (good : Split M P T w) :
    classes M T < classes M (w :: T) := by
  let forget (z : O × List O) := (z.1,z.2.tail)
  let rows := Finset.univ.image (view M (w :: T))
  have er : rows.image forget = Finset.univ.image (view M T) := by
    unfold rows
    rw [Finset.image_image]
    rfl
  have le := Finset.card_image_le (s := rows) (f := forget)
  unfold classes
  rw [← er]
  refine lt_of_le_of_ne le ?_
  intro eq
  obtain ⟨B,oc,⟨x,y⟩,mem,ne⟩ := good
  have same := Finset.card_image_iff.mp eq
    (Finset.mem_image_of_mem (view M (w :: T)) (Finset.mem_univ x))
    (Finset.mem_image_of_mem (view M (w :: T)) (Finset.mem_univ y))
    (oc.2 (x,y) mem)
  exact ne (List.cons.inj (congrArg Prod.snd same)).1

/-- All choices of effective splits terminate. At each nonterminal node
a short split can be constructed, unless a global obstruction is known. -/
inductive Settles : List (List A) → ℕ → Prop where
  | done {T k} : Fits M P T → Settles T k
  | stop {T k} : Blocked M P → Settles T k
  | more {T k} :
      (∃ w, w.length < Fintype.card (X × X) ∧ Split M P T w) →
      (∀ w, Split M P T w → Settles (w :: T) k) → Settles T (k+1)

theorem bounded (T : List (List A)) (k : ℕ) (room : Fintype.card X ≤ classes M T + k) :
    Settles M P T k := by
  induction k generalizing T with
  | zero =>
    by_cases ok : Fits M P T
    · exact .done ok
    obtain ⟨B,c⟩ := next_conflict M P ok
    rcases resolve M P c with fail | ⟨p,hp,w,_,ne⟩
    · exact .stop fail
    have inc := increase M P (T := T) (w := w) ⟨B,c,p,hp,ne⟩
    have := classes_le M (w :: T)
    omega
  | succ k ih =>
    by_cases ok : Fits M P T
    · exact .done ok
    obtain ⟨B,c⟩ := next_conflict M P ok
    rcases resolve M P c with fail | ⟨p,hp,w,len,ne⟩
    · exact .stop fail
    refine .more ⟨w,len,B,c,p,hp,ne⟩ ?_
    intro v split
    exact ih _ (by have := increase M P split; omega)

theorem from_initial :
    Settles M P [] (Fintype.card X - classes M []) :=
  bounded M P _ _ (by omega)

/-- The generator uses the current conflict as input, not a preselected
list of useful experiments. Its products are the new lists of tests. -/
def experiments : Generation.Law (List (List A)) (List A) :=
  {e | ∃ T, e.inputs = [T] ∧ e.output = e.kind :: T ∧
    e.kind.length < Fintype.card (X × X) ∧ Split M P T e.kind}

open Generation in
theorem deliver {T : List (List A)} {k : ℕ} (h : Settles M P T k)
    (ok : ∃ I ∈ P, Respects M.profile I) :
    ∃ V : List (List A), V.length ≤ T.length + k ∧ V ∈ closure (experiments M P) {T} ∧ Fits M P V := by
  induction h with
  | @done T k fit => exact ⟨T,Nat.le_add_right _ _,seed rfl,fit⟩
  | stop b => exact (excluded M P b ok).elim
  | @more T k more _ ih =>
    obtain ⟨w,len,sep⟩ := more
    obtain ⟨V,cost,reach,fit⟩ := ih w sep
    have one : w :: T ∈ closure (experiments M P) {T} := by
      apply closed (experiments M P) {T} ⟨w,[T],w::T⟩ ⟨T,rfl,rfl,len,sep⟩
      exact fun _ h => seed (List.mem_singleton.mp h)
    refine ⟨V,by simp only [List.length_cons] at cost; omega,?_,fit⟩
    exact least (Set.singleton_subset_iff.mpr one) (closed _ _) reach

open Generation in
/-- An unrestricted profile is sufficient iff a finite conflict-driven
log from the initial reading produces a sufficient view. -/
theorem finite_tests_iff :
    (∃ I ∈ P, Respects M.profile I) ↔
    ∃ V : List (List A), V.length ≤ Fintype.card X - classes M [] ∧
      (∃ l, Log (experiments M P) {[]} l ∧ V ∈ stock {[]} l) ∧ Fits M P V := by
  constructor
  · intro h
    obtain ⟨V,cost,reach,fit⟩ := deliver M P (from_initial M P) h
    exact ⟨V,by simpa using cost,log_iff.mp reach,fit⟩
  · rintro ⟨V,_,_,I,mem,ok⟩
    refine ⟨I,mem,fun x y same => ok x y ?_⟩
    have r : M.read x = M.read y := congrFun same []
    simp only [view,r,same]

end Ipse.Separation
end
