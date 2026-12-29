import Frontier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Basic

/-!
# Work to connect a finite proof frontier

A task returns only on completion. Its duration is a positive number of ticks
or zero for permanent silence. All routes use the same progress counter for
each task. One tick buys one unit of work, independently of planning cost.
The scheduler's private state can include its entire observation history.
-/

namespace Horos.Schedule

open Finset
noncomputable section
open scoped Classical

variable {U M : Type} [Fintype U] [DecidableEq U]

/-- Returning no task spends one tick waiting. A stopped scheduler can
be extended by waiting forever. The durations are not an input. -/
structure Policy (U M : Type) where
  init : M
  step : M → Finset U → Option U × M

def reported (t w : U → ℕ) : Finset U :=
  univ.filter fun x => 0 < t x ∧ t x ≤ w x

omit [DecidableEq U] in
@[simp] theorem mem_reported {t w : U → ℕ} {x : U} :
    x ∈ reported t w ↔ 0 < t x ∧ t x ≤ w x := by simp [reported]

def run (P : Policy U M) (t : U → ℕ) : ℕ → (U → ℕ) × M
  | 0 => (fun _ => 0, P.init)
  | n + 1 =>
    let s := run P t n
    let a := P.step s.2 (reported t s.1)
    (fun x => s.1 x + if some x = a.1 then 1 else 0, a.2)

def success (F : Finset (Finset U)) (P : Policy U M) (t : U → ℕ) (n : ℕ) : Prop :=
  Delivers F (reported t (run P t n).1)

/-- Largest size among inclusion-minimal sets meeting all routes. -/
def width (F : Finset (Finset U)) : ℕ :=
  (frontier (Hits F)).sup card

variable {F : Finset (Finset U)} {P : Policy U M} {t t' : U → ℕ} {n m : ℕ}

theorem work_mono (h : m ≤ n) (x : U) :
    (run P t m).1 x ≤ (run P t n).1 x := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [run]
    exact le_trans ih (Nat.le_add_right _ _)

theorem work_budget (T : Finset U) (P : Policy U M) (t : U → ℕ) (n : ℕ) :
    ∑ x ∈ T, (run P t n).1 x ≤ n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h : ∀ a : Option U, ∑ x ∈ T, (if some x = a then 1 else 0 : ℕ) ≤ 1 := by
      rintro (_ | a)
      · simp
      by_cases ha : a ∈ T
      · rw [sum_eq_single_of_mem a ha]
        · simp
        · intro b _ hne
          simp [hne]
      · apply le_trans (b := 0) _ (by decide)
        apply le_of_eq
        exact sum_eq_zero fun b hb => ite_eq_right fun (eq : some b = some a) => ha (Option.some.inj eq ▸ hb)
    rw [run]
    simp only [sum_add_distrib]
    exact Nat.add_le_add ih (h _)

/-- As long as the cheapened task has not returned, every observation
and the scheduler's entire private state coincide on both inputs. -/
theorem hidden_change {x : U} (other : ∀ y, y ≠ x → t' y = t y)
    (slow : (run P t n).1 x < t x) (fast : (run P t n).1 x < t' x) :
    run P t' n = run P t n ∧ reported t' (run P t' n).1 = reported t (run P t n).1 := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    ext y
    simp [run]
    omega
  | succ n ih =>
    have mono : (run P t n).1 x ≤ (run P t (n+1)).1 x := work_mono (by omega) x
    obtain ⟨hr, hd⟩ := ih (lt_of_le_of_lt mono slow) (lt_of_le_of_lt mono fast)
    rw [hr] at hd
    have hs : run P t' (n+1) = run P t (n+1) := by
      rw [run, run, hr, hd]
    refine ⟨hs, ?_⟩
    rw [hs]
    ext y
    by_cases hy : y = x
    · subst y
      simp [Nat.not_le.mpr slow, Nat.not_le.mpr fast]
    · simp [other y hy]

theorem success_mono (h : m ≤ n) (hs : success F P t m) : success F P t n := by
  obtain ⟨S, hS, hs⟩ := hs
  refine ⟨S, hS, fun x hx => ?_⟩
  obtain ⟨hp, hc⟩ := mem_reported.mp (hs hx)
  exact mem_reported.mpr ⟨hp, le_trans hc (work_mono h x)⟩

/-- A hard instance for every deterministic policy. Even the adversarial
instance has only finite durations. A support of cost at most t + |U|
exists but success takes at least |T| t ticks. -/
theorem adversary (P : Policy U M) {T : Finset U} (hT : Blocker F T)
    (hne : T.Nonempty) {k : ℕ} (hk : 0 < k) :
    ∃ (t : U → ℕ) (S : Finset U), (∀ x, 0 < t x) ∧ S ∈ F ∧
      (∑ y ∈ S, t y) ≤ k + Fintype.card U ∧
      ∀ n, success F P t n → T.card * k ≤ n := by
  let n := T.card * k - 1
  let t := fun y : U => if y ∈ T then T.card * k + 1 else 1
  have hpos : 0 < T.card * k := Nat.mul_pos (card_pos.mpr hne) hk
  have hn : n < T.card * k := by unfold n; omega
  have cheap : ∃ x ∈ T, (run P t n).1 x < k := by
    by_contra! bad
    have h := le_trans (sum_le_sum bad) (work_budget T P t n)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at h
    exact hn.not_ge h
  obtain ⟨x, hx, hcheap⟩ := cheap
  let t' := fun y => if y = x then k else t y
  have silent (y : U) (hy : y ∈ T) : (run P t n).1 y < t y := by
    have h := work_budget {y} P t n
    simp only [sum_singleton] at h
    simpa [t, hy] using (lt_trans (lt_of_le_of_lt h hn) (Nat.lt_succ_self _))
  have hd := (hidden_change (t' := t') (fun y hy => ite_eq_right hy) (silent x hx)
    (by simpa [t'] using hcheap)).2
  obtain ⟨S, hS, hinter⟩ := hT.privateSupport hx
  refine ⟨t', S, ?_, hS, ?_, ?_⟩
  · intro y
    simp [t', t]
    split_ifs <;> omega
  · have hsx : x ∈ S := (mem_inter.mp (show x ∈ S ∩ T by simp [hinter])).1
    rw [← sum_erase_add S _ hsx]
    have hone : ∀ y ∈ S.erase x, t' y = 1 := by
      intro y hy
      obtain ⟨hne, hmem⟩ := mem_erase.mp hy
      have hnot : y ∉ T := by
        intro h
        have : y ∈ S ∩ T := mem_inter.mpr ⟨hmem, h⟩
        exact hne (mem_singleton.mp (hinter ▸ this))
      simp [t', t, hne, hnot]
    rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
    simpa [t', Nat.add_comm] using Nat.add_le_add_left
      (card_le_univ (S.erase x)) k
  · intro m hs
    by_contra! hlt
    have hwin := success_mono (show m ≤ n by unfold n; omega) hs
    unfold success at hwin
    rw [hd] at hwin
    obtain ⟨R, hR, hsub⟩ := hwin
    obtain ⟨y, hy, hm⟩ := hT.1 R hR
    exact (silent y hm).not_ge (mem_reported.mp (hsub hy)).2

/-- Against any completing support, including a cheapest one. The guarantee
is b × total work ≤ a × support cost + d, avoiding rounding of fractions. -/
def guarantee (F : Finset (Finset U)) (P : Policy U M) (a b d : ℕ) : Prop :=
  ∀ t : U → ℕ, ∀ S ∈ F, (∀ x ∈ S, 0 < t x) →
    ∃ n, success F P t n ∧ b * n ≤ a * (∑ x ∈ S, t x) + d

theorem lower_bound {a b d : ℕ} (h : guarantee F P a b d) :
    b * width F ≤ a := by
  by_contra! small
  have nonempty : (frontier (Hits F)).Nonempty := by
    by_contra empty
    simp [width, not_nonempty_iff_eq_empty.mp empty] at small
  obtain ⟨T, hT, he⟩ := exists_mem_eq_sup (frontier (Hits F)) nonempty card
  unfold width at small
  rw [he] at small
  have hne : T.Nonempty := card_pos.mp (by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at small)
  let k := a * Fintype.card U + d + 1
  obtain ⟨t, S, hfin, hS, hc, htime⟩ :=
    adversary P (show Blocker F T from mem_frontier.mp hT) hne
      (show 0 < k by unfold k; omega)
  obtain ⟨n, hs, hn⟩ := h t S hS (fun x _ => hfin x)
  have hl := Nat.mul_le_mul_left b (htime n hs)
  rw [← Nat.mul_assoc] at hl
  have hlt := le_trans (Nat.mul_le_mul_right k small) hl
  rw [Nat.succ_mul] at hlt
  have hut := Nat.mul_le_mul_left a hc
  rw [Nat.mul_add] at hut
  have hk : a * Fintype.card U + d < k := by unfold k; omega
  omega

/-- Choose an inclusion-minimal blocker of the remaining problem. The
choice depends only on the available reports, never on actual durations. -/
def pick (F : Finset (Finset U)) (D : Finset U) : Finset U :=
  if h : Delivers F D then ∅ else (blocked_iff.mpr h).exists_blocker.choose

theorem pick_spec {D : Finset U} (h : ¬ Delivers F D) :
    pick F D ⊆ Dᶜ ∧ Blocker F (pick F D) := by
  rw [pick, dite_eq_right h]
  exact (blocked_iff.mpr h).exists_blocker.choose_spec

def Selects (F : Finset (Finset U)) (choose : Finset U → Finset U) :=
  ∀ D, ¬ Delivers F D → choose D ⊆ Dᶜ ∧ Blocker F (choose D)

section
variable (choose : Finset U → Finset U)

/-- Serialize a round's distinct tasks. Reports received during a round
are used only when the queue empties. -/
def queue (l : List U) (D : Finset U) : List U :=
  if l = [] then (choose D).toList else l

def policy : Policy U (List U) where
  init := []
  step l D := ((queue choose l D).head?, (queue choose l D).tail)

private theorem serve {l : List U} (hne : l ≠ [])
    (hl : queue choose (run (policy choose) t n).2
      (reported t (run (policy choose) t n).1) = l) :
    (run (policy choose) t (n + l.length)).2 = [] ∧
    ∀ x ∈ l, (run (policy choose) t n).1 x < (run (policy choose) t (n + l.length)).1 x := by
  induction l generalizing n with
  | nil => contradiction
  | cons u l ih =>
    have state : (run (policy choose) t (n+1)).2 = l := by
      rw [run]
      change (queue choose _ _).tail = l
      rw [hl]
      rfl
    have served : (run (policy choose) t n).1 u < (run (policy choose) t (n+1)).1 u := by
      conv => rhs; rw [run]
      change _ < _ + if some u = (queue choose _ _).head? then 1 else 0
      rw [hl]
      simp
    rw [List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    by_cases he : l = []
    · simp [he, state, served]
    have qnext : queue choose (run (policy choose) t (n+1)).2
        (reported t (run (policy choose) t (n+1)).1) = l := by
      simp [queue, state, he]
    obtain ⟨last, paid⟩ := ih he qnext
    refine ⟨last, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt_of_lt_of_le served (work_mono (by omega) _)
    · exact lt_of_le_of_lt (work_mono (Nat.le_succ n) _) (paid x hx)

/-- A round decreases the amount of work still owed to *any* finite
support. The scheduler does not need to know which support is cheapest. -/
private theorem progress (valid : Selects F choose) {S : Finset U} (hS : S ∈ F) (finite : ∀ x ∈ S, 0 < t x)
    (start : (run (policy choose) t n).2 = []) (wait : ¬ success F (policy choose) t n) :
    ∃ m ≤ n + width F, (run (policy choose) t m).2 = [] ∧
      (∑ x ∈ S, (t x - (run (policy choose) t m).1 x)) <
      (∑ x ∈ S, (t x - (run (policy choose) t n).1 x)) := by
  let D := reported t (run (policy choose) t n).1
  let T := choose D
  obtain ⟨hsub, hblock⟩ := valid D (show ¬ Delivers F D from wait)
  obtain ⟨x, hx, ht⟩ := hblock.1 S hS
  have hlist : T.toList ≠ [] := by
    have : x ∈ T.toList := mem_toList.mpr ht
    intro h
    simp [h] at this
  obtain ⟨finish, paid⟩ := serve choose hlist
    (show queue choose (run (policy choose) t n).2 D = T.toList by simp [queue, start, T])
  refine ⟨n + T.toList.length, ?_, finish, ?_⟩
  · rw [length_toList]
    exact Nat.add_le_add_left (le_sup (f := card) (mem_frontier.mpr hblock)) _
  apply sum_lt_sum
  · intro y _
    exact Nat.sub_le_sub_left (work_mono (by omega) y) _
  · refine ⟨x, hx, ?_⟩
    have hxD : x ∉ reported t (run (policy choose) t n).1 := mem_compl.mp (hsub ht)
    rw [mem_reported] at hxD
    have := finite x hx
    have := paid x (mem_toList.mpr ht)
    omega

theorem upper_bound_for (valid : Selects F choose) :
    guarantee F (policy choose) (width F) 1 0 := by
  intro t S hS finite
  suffices h : ∀ fuel n : ℕ, (run (policy choose) t n).2 = [] →
      (∑ x ∈ S, (t x - (run (policy choose) t n).1 x)) ≤ fuel →
      ∃ m, success F (policy choose) t m ∧ m ≤ n + width F * fuel by
    simpa using h (∑ x ∈ S, t x) 0 rfl (by simp [run])
  intro fuel
  induction fuel with
  | zero =>
    intro n hstart hdebt
    by_cases solved : success F (policy choose) t n
    · exact ⟨n, solved, by omega⟩
    obtain ⟨_, _, _, less⟩ := progress choose valid hS finite hstart solved
    omega
  | succ fuel ih =>
    intro n hstart hdebt
    by_cases solved : success F (policy choose) t n
    · exact ⟨n, solved, by omega⟩
    obtain ⟨m, hlen, hready, less⟩ := progress choose valid hS finite hstart solved
    obtain ⟨k, successK, hbound⟩ := ih m hready (by omega)
    refine ⟨k, successK, ?_⟩
    rw [Nat.mul_succ]
    omega

end

def scheduler (F : Finset (Finset U)) := policy (pick F)

theorem upper_bound (F : Finset (Finset U)) :
    guarantee F (scheduler F) (width F) 1 0 :=
  upper_bound_for (pick F) (fun _ h => pick_spec h)

/-- Exact deterministic competitive factor. A fixed additive allowance
does not improve it, even if the competing policy uses arbitrary memory. -/
theorem optimal (F : Finset (Finset U)) (a b d : ℕ) :
    (∃ (M : Type) (P : Policy U M), guarantee F P a b d) ↔ b * width F ≤ a := by
  constructor
  · rintro ⟨_, _, h⟩
    exact lower_bound h
  · intro h
    refine ⟨List U, scheduler F, ?_⟩
    intro t S hS hfin
    obtain ⟨n, hn, bound⟩ := upper_bound F t S hS hfin
    refine ⟨n, hn, ?_⟩
    simp only [Nat.one_mul, Nat.add_zero] at bound
    have hmul := Nat.mul_le_mul_left b bound
    rw [← Nat.mul_assoc] at hmul
    exact le_trans hmul (le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _))

end
end Horos.Schedule
