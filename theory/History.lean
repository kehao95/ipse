import Discovery
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! EVOLUTION §§1–4. Observations and allowed continuations determine what can be
forgotten. All machines here are deterministic. A rejected operation, a timeout
or an exhausted budget must be represented explicitly when observable. -/

namespace Horos.History

/-- A rule may use two proofs at one design. Independent witnesses need not fit. -/
theorem separate_witnesses :
    (∃ d : Bool, d = true) ∧ (∃ d : Bool, d = false) ∧
    ¬ ∃ d : Bool, d = true ∧ d = false := by simp

variable {H A O Z Y : Type}

/-- The output can be recovered from the summary on the histories actually met. -/
def Depends (π : H → Z) (f : H → Y) : Prop :=
  ∀ ⦃h k⦄, π h = π k → f h = f k

/-- Instantiating f with the new summary after a step gives the exact migration
criterion. Choosing a representative is an existence proof, not an algorithm. -/
theorem factor_iff (π : H → Z) (f : H → Y) :
    (∃ g : Set.range π → Y, ∀ h, g (Set.rangeFactorization π h) = f h) ↔ Depends π f := by
  constructor
  · rintro ⟨g, hg⟩ h k e
    rw [← hg h, ← hg k]
    exact congrArg g (Subtype.ext e)
  · intro hf
    exact ⟨fun z => f (Classical.choose z.property),
      fun h => hf (Classical.choose_spec (Set.rangeFactorization π h).property)⟩

theorem lossless_if_arbitrary_questions (π : H → Z) :
    (∀ f : H → Prop, Depends π f) ↔ Function.Injective π := by
  constructor
  · intro hh h k e
    exact (hh (fun v => h = v) e).mp rfl
  · exact fun hin f _ _ e => congrArg f (hin e)

/-- Merely sharing some usable evidence is not transitive. -/
theorem overlap : ¬ ∀ p q r : Bool → Prop,
    (∃ b, p b ∧ q b) → (∃ b, q b ∧ r b) → ∃ b, p b ∧ r b := by
  intro h
  obtain ⟨b, e, e'⟩ := h (fun b => b = false) (fun _ => True)
    (fun b => b = true) ⟨false, rfl, trivial⟩ ⟨true, trivial, rfl⟩
  exact Bool.false_ne_true (e.symm.trans e')

structure System (H A O : Type) where
  step : H → A → H
  read : H → O

namespace System
variable (X : System H A O)

def run (h : H) (s : List A) := s.foldl X.step h
def profile (h : H) (s : List A) := X.read (X.run h s)
def Same (h k : H) := X.profile h = X.profile k

/-- Sound local update needs agreement on both the readout and the next summary. -/
def Closed (π : H → Z) :=
  Depends π X.read ∧ ∀ a, Depends π (fun h => π (X.step h a))

theorem closed_iff (π : H → Z) :
    X.Closed π ↔ (∃ o : Set.range π → O, ∀ h, o (Set.rangeFactorization π h) = X.read h) ∧
      ∀ a, ∃ u : Set.range π → Z, ∀ h, u (Set.rangeFactorization π h) = π (X.step h a) := by
  simp only [Closed, factor_iff]

variable {X} {h k : H} {π : H → Z}

theorem Same.now (e : X.Same h k) : X.read h = X.read k := congrFun e []
theorem Same.step (e : X.Same h k) (a : A) : X.Same (X.step h a) (X.step k a) :=
  funext fun w => congrFun e (a :: w)

/-- A finite sequence of old steps cannot separate histories already equivalent. -/
theorem Same.run (e : X.Same h k) (s : List A) : X.Same (X.run h s) (X.run k s) := by
  induction s generalizing h k with
  | nil => exact e
  | cons a s ih => exact ih (e.step a)

theorem Closed.preserves (c : X.Closed π) (e : π h = π k) : X.Same h k := by
  apply funext
  intro s
  induction s generalizing h k with
  | nil => exact c.1 e
  | cons a s ih => exact ih (c.2 a e)

/-- The profile is itself updatable and factors through every closed summary. -/
theorem coarsest (X : System H A O) :
    X.Closed X.profile ∧ ∀ {Z : Type} (π : H → Z), X.Closed π → Depends π X.profile :=
  ⟨⟨fun _ _ e => Same.now e, fun a _ _ e => Same.step e a⟩,
    fun _ c _ _ e => c.preserves e⟩

theorem methods (c : X.Closed π) (m n : H → H) (e : ∀ v, π (m v) = π (n v)) :
    ∀ v, X.Same (m v) (n v) := fun v => c.preserves (e v)

theorem finer (X' : System H A Y) (sameStep : X'.step = X.step)
    (oldFromNew : Depends X'.read X.read) (e : X'.Same h k) : X.Same h k := by
  apply funext
  intro w
  unfold profile run
  rw [← sameStep]
  exact oldFromNew (congrFun e w)

/-! One failed update generates a new observation without enumerating all
continuations. The observer may itself describe the result of a search. -/

/-- Pull back just the observation on which an attempted update failed. -/
def refineAt (X : System H A O) (π : H → Z) (a : A) (h : H) :=
  (π h, π (X.step h a))

/-- If the current reading is available, nonclosure is exactly a collision
that one more experiment can separate. Finding it need not be decidable. -/
theorem collision_iff (reads : Depends π X.read) :
    ¬ X.Closed π ↔ ∃ (a : A) (h k : H),
      π h = π k ∧ X.refineAt π a h ≠ X.refineAt π a k := by
  constructor
  · intro failed
    by_contra! none
    exact failed ⟨reads, fun a h k e => congrArg Prod.snd (none a h k e)⟩
  · rintro ⟨a,h,k,e,ne⟩ closed
    exact ne (Prod.ext e (closed.2 a e))

/-- Every updatable solution retaining the old data already determines
the new observation. Thus the refinement is strict for the working
representation but loses no solution to the original synthesis problem. -/
def refineTask (X : System H A O) (π : H → Z) (a : A) (Y : Type) :
    Refinement (fun σ : H → Y => X.Closed σ ∧ Depends σ π)
      (fun σ : H → Y => X.Closed σ ∧ Depends σ (X.refineAt π a)) :=
  ⟨id, fun _ ok => ⟨ok.1, fun _ _ e => congrArg Prod.fst (ok.2 e)⟩⟩

theorem refineTask_exact (X : System H A O) (π : H → Z) (a : A) (Y : Type) :
    (X.refineTask π a Y).Exact := by
  intro σ h
  exact ⟨σ, ⟨h.1, fun _ _ eq => Prod.ext (h.2 eq) (h.2 (h.1.2 a eq))⟩, rfl⟩

/-- Starting with the current reading, every such refinement still forgets
all differences invisible to the allowed continuations. -/
theorem refineAt_preserves (old : Depends X.profile π) (a : A) :
    Depends X.profile (X.refineAt π a) :=
  fun _ _ h => Prod.ext (old h) (old (Same.step h a))

/-- Each refinement compares a pair on all current tests and after each next step. -/
def Agree (X : System H A O) : ℕ → H → H → Prop
  | 0, h, k => X.read h = X.read k
  | n+1, h, k => X.Agree n h k ∧ ∀ a, X.Agree n (X.step h a) (X.step k a)

theorem agree_iff (X : System H A O) (n : ℕ) (h k : H) :
    X.Agree n h k ↔ ∀ s : List A, s.length ≤ n → X.profile h s = X.profile k s := by
  induction n generalizing h k with
  | zero =>
    constructor
    · rintro e (_ | ⟨a, s⟩) len
      · exact e
      · simp at len
    · exact fun e => e [] (le_refl 0)
  | succ n ih =>
    constructor
    · rintro ⟨e, next⟩ (_ | ⟨a, s⟩) len
      · exact (ih h k).mp e [] (Nat.zero_le n)
      · exact (ih _ _).mp (next a) s (Nat.le_of_succ_le_succ len)
    · intro e
      exact ⟨(ih h k).mpr fun s len => e s (Nat.le_succ_of_le len),
        fun a => (ih _ _).mpr fun s len => e (a :: s) (Nat.succ_le_succ len)⟩

def Stable (X : System H A O) (n : ℕ) := ∀ ⦃h k⦄, X.Agree n h k → X.Agree (n+1) h k

theorem stable_iff_same {n : ℕ} (st : X.Stable n) : X.Agree n h k ↔ X.Same h k := by
  constructor
  · intro e
    apply funext
    intro w
    induction w generalizing h k with
    | nil => exact (X.agree_iff n h k).mp e [] (Nat.zero_le _)
    | cons a s ih => exact ih ((st e).2 a)
  · exact fun e => (X.agree_iff n h k).mpr fun s _ => congrFun e s

/-- Every proper refinement removes at least one ordered pair. No claim that this
quadratic bound is tight, nor that finite samples cover all reachable states. -/
theorem stabilizes [Fintype H] (X : System H A O) :
    ∃ n ≤ Fintype.card (H × H), X.Stable n := by
  classical
  let pairs (n : ℕ) := (Finset.univ : Finset (H × H)).filter fun p => X.Agree n p.1 p.2
  have drop (i : ℕ) (st : ¬ X.Stable i) : (pairs (i+1)).card < (pairs i).card := by
    apply Finset.card_lt_card
    constructor
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro back
      apply st
      intro h k e
      exact (Finset.mem_filter.mp (back (show (h,k) ∈ pairs i from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))).2
  have aux (m i : ℕ) (bound : (pairs i).card ≤ m) : ∃ n ≤ i + m, X.Stable n := by
    induction m generalizing i with
    | zero =>
      refine ⟨i, le_rfl, ?_⟩
      by_contra notStable
      have := drop i notStable
      omega
    | succ m ih =>
      by_cases st : X.Stable i
      · exact ⟨i, by omega, st⟩
      obtain ⟨n, hn, ok⟩ := ih (i+1) (by have := drop i st; omega)
      exact ⟨n, by omega, ok⟩
  simpa only [Nat.zero_add] using aux _ 0 (Finset.card_le_univ _)

end System

/-! A nonempty sequence of lower bounds. Queries ask feasibility for every cap.
No bottom element or decidable comparison is required. -/
inductive Bounds (α : Type)
  | one (a : α)
  | push (p : Bounds α) (a : α)

namespace Bounds
variable {α : Type} [SemilatticeSup α]

def join : Bounds α → α
  | one a => a
  | push p a => p.join ⊔ a

def permits : Bounds α → α → Prop
  | one a, w => a ≤ w
  | push p a, w => p.permits w ∧ a ≤ w

def feasible (s : Bounds α) (u : α) := ∃ w, s.permits w ∧ w ≤ u

theorem same_upper_iff (a b : α) :
    (∀ w, a ≤ w ↔ b ≤ w) ↔ a = b := by
  constructor
  · intro eq
    exact le_antisymm ((eq b).mpr le_rfl) ((eq a).mp le_rfl)
  · intro eq; rw [eq]; simp

/-- Exactly preserving every choice of witness determines the replacement. -/
theorem pair_iff (a b z : α) :
    (∀ w, z ≤ w ↔ a ≤ w ∧ b ≤ w) ↔ z = a ⊔ b := by
  simp only [← sup_le_iff]
  exact same_upper_iff _ _

theorem permits_iff (s : Bounds α) (w : α) : s.permits w ↔ s.join ≤ w := by
  induction s with
  | one a => rfl
  | push p a ih => exact (and_congr_left' ih).trans sup_le_iff.symm

theorem feasible_iff (s : Bounds α) (u : α) : s.feasible u ↔ s.join ≤ u := by
  constructor
  · rintro ⟨w, h, hw⟩
    exact ((s.permits_iff w).mp h).trans hw
  · exact fun h => ⟨s.join, (s.permits_iff _).mpr le_rfl, h⟩

theorem same_now (s t : Bounds α) : s.feasible = t.feasible ↔ s.join = t.join := by
  rw [← same_upper_iff s.join t.join]
  exact ⟨fun e w => by rw [← feasible_iff, ← feasible_iff, e],
    fun e => funext fun w => propext ((s.feasible_iff w).trans ((e w).trans (t.feasible_iff w).symm))⟩

def appending (α : Type) [SemilatticeSup α] : System (Bounds α) α (α → Prop) :=
  ⟨push, feasible⟩

theorem append_exact (s t : Bounds α) :
    (appending α).Same s t ↔ s.join = t.join := by
  have c : (appending α).Closed join :=
    ⟨fun p q e => (p.same_now q).mpr e,
      fun a _ _ e => congrArg (fun z => z ⊔ a) e⟩
  exact ⟨fun e => (s.same_now t).mp e.now, fun e => c.preserves e⟩

/-- Newest prefix first. Popping the last remaining bound enters the visible
inapplicable state, coded by none and an empty stack. -/
def prefixes : Bounds α → List α
  | one a => [a]
  | push p a => (p.join ⊔ a) :: p.prefixes

def stack : Option (Bounds α) → List α
  | none => []
  | some p => p.prefixes

def edit : Option (Bounds α) → Option α → Option (Bounds α)
  | none, _ => none
  | some (one _), none => none
  | some (push p _), none => some p
  | some p, some a => some (push p a)

def editable (α : Type) [SemilatticeSup α] :
    System (Option (Bounds α)) (Option α) (Option (α → Prop)) :=
  ⟨edit, Option.map feasible⟩

theorem stack_top (s : Bounds α) : s.prefixes.head? = some s.join := by cases s <;> rfl

theorem stack_closed : (editable α).Closed stack := by
  constructor
  · rintro (_ | s) (_ | t) e
    · rfl
    · cases t <;> contradiction
    · cases s <;> contradiction
    · change s.prefixes = t.prefixes at e
      have j : s.join = t.join := Option.some.inj (by rw [← s.stack_top, ← t.stack_top, e])
      exact congrArg some ((s.same_now t).mpr j)
  · rintro (_ | a) s t e
    · have tail (v : Option (Bounds α)) : stack (edit v none) = (stack v).tail := by
        cases v with
        | none => rfl
        | some p => cases p <;> rfl
      change stack (edit s none) = stack (edit t none)
      rw [tail, tail, e]
    · have extend (v : Option (Bounds α)) :
          stack (edit v (some a)) = ((stack v).head?.map (· ⊔ a)).toList ++ stack v := by
        cases v with
        | none => rfl
        | some p => cases p <;> rfl
      change stack (edit s (some a)) = stack (edit t (some a))
      rw [extend, extend, e]

theorem undo_exact (s t : Bounds α) :
    (editable α).Same (some s) (some t) ↔ s.prefixes = t.prefixes := by
  refine ⟨?_, fun e => stack_closed.preserves (h := some s) (k := some t) e⟩
  induction s generalizing t with
  | one a =>
    intro e
    have j := ((one a).same_now t).mp (Option.some.inj e.now)
    cases t with
    | one b => exact congrArg (fun z => [z]) j
    | push p b =>
      have h : none = some p.feasible := (e.step none).now
      contradiction
  | push s a ih =>
    intro e
    have j := ((push s a).same_now t).mp (Option.some.inj e.now)
    cases t with
    | one b =>
      have h : some s.feasible = none := (e.step none).now
      contradiction
    | push p b => exact congrArg₂ List.cons j (ih p (e.step none))

theorem undo_separates :
    let s := push (one 1) 3
    let t := push (one 2) 3
    (appending ℕ).Same s t ∧ ¬ (editable ℕ).Same (some s) (some t) := by
  simp only [append_exact, undo_exact]
  decide

theorem undo_still_merges :
    (editable ℕ).Same (some (push (one 3) 1)) (some (push (one 3) 2)) :=
  (undo_exact _ _).mpr (by decide)

end Bounds

/-! A new question may distinguish problems with the same old answer. -/
namespace Radius

/- PHILOSOPHY §2. The two lower bounds agree, but their equality tests differ. -/
def ends (x : ℝ) := max |x - 1| |x + 1|
def box (x y : ℝ) := max (ends x) (ends y)

theorem axis {x m : ℝ} (h : ends x ≤ m) : 1 ≤ m ∧ (m = 1 → x = 0) := by
  obtain ⟨l, r⟩ := max_le_iff.mp h
  have a := (neg_le_abs (x - 1)).trans l
  have b := (le_abs_self (x + 1)).trans r
  exact ⟨by linarith, fun e => by linarith⟩

theorem viaX (x y : ℝ) : 1 ≤ box x y ∧ (box x y = 1 → x = 0) :=
  axis (le_max_left _ _)

theorem viaY (x y : ℝ) : 1 ≤ box x y ∧ (box x y = 1 → y = 0) :=
  axis (le_max_right _ _)

theorem box_eq (x y : ℝ) : box x y = 1 ↔ x = 0 ∧ y = 0 := by
  constructor
  · exact fun h => ⟨(viaX x y).2 h, (viaY x y).2 h⟩
  · rintro ⟨rfl, rfl⟩
    simp [box, ends]

def Within (f : ℝ → ℝ) (ε r : ℝ) : Prop :=
  ∀ x, f x ≤ 1 + ε → |x| ≤ r

def plateau (t x : ℝ) := max 1 (|x| + t)
def slope (s x : ℝ) := 1 + s * |x|

theorem plateau_min {t : ℝ} (ht : t ≤ 1) :
    plateau t 0 = 1 ∧ ∀ x, 1 ≤ plateau t x :=
  ⟨by simpa [plateau] using ht, fun _ => le_max_left _ _⟩

theorem plateau_radius {t ε r : ℝ} (ht : t ≤ 1) (he : 0 ≤ ε) :
    Within (plateau t) ε r ↔ 1 + ε - t ≤ r := by
  have e := abs_of_nonneg (show 0 ≤ 1 + ε - t by linarith)
  constructor
  · intro h
    have l := h (1 + ε - t) (max_le (by linarith) (by rw [e]; linarith))
    rwa [e] at l
  · intro h x hx
    have := (le_max_right _ _).trans hx
    linarith

theorem plateau_separates :
    ¬ Within (plateau 0) 0 (1 / 2) ∧ Within (plateau 1) 0 (1 / 2) := by
  rw [plateau_radius zero_le_one le_rfl, plateau_radius le_rfl le_rfl]
  constructor <;> linarith

theorem slope_min {s : ℝ} (hs : 0 < s) (x : ℝ) :
    1 ≤ slope s x ∧ (slope s x = 1 ↔ x = 0) := by
  have h := mul_nonneg hs.le (abs_nonneg x)
  exact ⟨le_add_of_nonneg_right h, by simp [slope, hs.ne']⟩

theorem slope_radius {s ε r : ℝ} (hs : 0 < s) (he : 0 ≤ ε) :
    Within (slope s) ε r ↔ ε ≤ s * r := by
  constructor
  · intro h
    have e := abs_of_nonneg (div_nonneg he hs.le)
    have q : slope s (ε / s) ≤ 1 + ε := by
      rw [slope, e, mul_div_cancel₀ _ hs.ne']
    have l := mul_le_mul_of_nonneg_left (h (ε / s) q) hs.le
    rwa [e, mul_div_cancel₀ _ hs.ne'] at l
  · intro h x hx
    exact (mul_le_mul_iff_right₀ hs).mp ((le_of_add_le_add_left hx).trans h)

end Radius
end Horos.History
