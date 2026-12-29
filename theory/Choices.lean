import Std

/-! Small finite choices in EVOLUTION §§6–7. The underlying costs and
the Boolean observations are the inputs. All comparisons below are
checked by reduction in Lean's kernel, without an external optimizer. -/

namespace Horos.Choices

/-! Each branch either uses the intermediate step or its direct proof. -/

def joint (direct build joinCost : Nat) (shared left right : Bool) : Nat :=
  let uses := left.toNat + right.toNat
  let builds := if shared && (left || right) then 1 else uses
  direct * (2 - uses) + build * builds + uses + joinCost

/-- The minimizers are unique. A shared X changes *both* branches. -/
theorem shared_step : ∀ a b : Bool,
    let tree := joint 3 3 1 false a b
    let dag := joint 3 3 1 true a b
    7 ≤ tree ∧ (tree = 7 ↔ a = false ∧ b = false) ∧
    6 ≤ dag ∧ (dag = 6 ↔ a = true ∧ b = true) := by decide

/-- The same phenomenon for two distinct goals, with no final join. -/
theorem two_goals : ∀ a b : Bool,
    let tree := joint 4 5 0 false a b
    let dag := joint 4 5 0 true a b
    8 ≤ tree ∧ (tree = 8 ↔ a = false ∧ b = false) ∧
    7 ≤ dag ∧ (dag = 7 ↔ a = true ∧ b = true) := by decide

/-! Storage. A redundant or unusable fill still costs its slot. -/

structure Store where
  fullA : Bool
  fullB : Bool
  lemmaAB : Bool
  fillA : Bool
  fillB : Bool
  deriving DecidableEq

def slots (s : Store) : Nat :=
  2 * (s.fullA.toNat + s.fullB.toNat + s.lemmaAB.toNat) +
    s.fillA.toNat + s.fillB.toNat

def delivery (full common fill : Bool) : Nat :=
  if full || (common && fill) then 1 else if common then 2 else 7

def cost (a b : Nat) (s : Store) : Nat :=
  a * delivery s.fullA s.lemmaAB s.fillA + b * delivery s.fullB s.lemmaAB s.fillB

def onlyA : Store := ⟨true, false, false, false, false⟩
def both : Store := ⟨true, true, false, false, false⟩
def viaA : Store := ⟨false, false, true, true, false⟩
def viaB : Store := ⟨false, false, true, false, true⟩
def viaBoth : Store := ⟨false, false, true, true, true⟩

theorem storage : ∀ a b l x y : Bool,
    let s : Store := ⟨a,b,l,x,y⟩
    (slots s ≤ 2 → 15 ≤ cost 8 1 s ∧ (cost 8 1 s = 15 ↔ s = onlyA)) ∧
    (slots s ≤ 3 → 10 ≤ cost 8 1 s ∧ (cost 8 1 s = 10 ↔ s = viaA)) ∧
    (slots s ≤ 4 → 9 ≤ cost 8 1 s ∧ (cost 8 1 s = 9 ↔ s = both ∨ s = viaBoth)) ∧
    (slots s ≤ 3 → 10 ≤ cost 1 8 s ∧ (cost 1 8 s = 10 ↔ s = viaB)) := by decide

theorem storage_attained :
    (slots onlyA, slots viaA, slots both, slots viaBoth, slots viaB) = (2,3,4,4,3) ∧
    (cost 8 1 onlyA, cost 8 1 viaA, cost 8 1 both, cost 8 1 viaBoth) = (15,10,9,9) ∧
    (cost 1 8 viaA, cost 1 8 viaB) = (17,10) := by decide

theorem replan (move : Nat) : move + cost 1 8 viaB < cost 1 8 viaA ↔ move < 7 := by
  change move + 10 < 17 ↔ _
  omega

/-! A different model from Schedule.lean. A probe here always answers
yes or no, even when the task would run forever in the other model. -/

inductive Probe where | A | B | C | D
open Probe
abbrev Input := Bool × Bool × Bool × Bool

def read : Probe → Input → Bool
  | A, (a,_,_,_) => a
  | B, (_,b,_,_) => b
  | C, (_,_,c,_) => c
  | D, (_,_,_,d) => d

def target : Input → Bool
  | (a,b,c,d) => (a && b) || (b && c) || (c && d)

def bits := [false, true]

def inputs : List Input :=
  bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map fun d => (a,b,c,d)

theorem covered (x : Input) : x ∈ inputs := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

inductive Tree where
  | answer (b : Bool)
  | ask (p : Probe) (yes no : Tree)

def Tree.eval : Tree → Input → Bool
  | .answer b, _ => b
  | .ask p y n, x => if read p x then y.eval x else n.eval x

def Tree.depth : Tree → Nat
  | .answer _ => 0
  | .ask _ y n => max y.depth n.depth + 1

def fits (t : Tree) (xs : List Input) := ∀ x ∈ xs, t.eval x = target x

def leaf (xs : List Input) : Bool := bits.any fun b => xs.all fun x => b == target x
def pos (p : Probe) (xs : List Input) := xs.filter (read p)
def neg (p : Probe) (xs : List Input) := xs.filter (fun x => !read p x)

def can : Nat → List Input → Bool
  | 0, xs => leaf xs
  | n+1, xs => leaf xs || [A,B,C,D].any (fun p => can n (pos p xs) && can n (neg p xs))

theorem leaf_iff (xs : List Input) : leaf xs = true ↔ ∃ b, fits (.answer b) xs := by
  simp [leaf, bits, List.all_eq_true, fits, Tree.eval]

theorem ask_iff (p : Probe) (y n : Tree) (xs : List Input) :
    fits (.ask p y n) xs ↔ fits y (pos p xs) ∧ fits n (neg p xs) := by
  simp only [fits, pos, neg, List.mem_filter, Tree.eval, Bool.not_eq_true']
  constructor
  · intro h
    constructor
    · rintro x ⟨hx, h1⟩
      simpa [h1] using h x hx
    · rintro x ⟨hx, h0⟩
      simpa [h0] using h x hx
  · rintro ⟨hy, hn⟩ x hx
    cases h : read p x
    · exact hn x ⟨hx,h⟩
    · exact hy x ⟨hx,h⟩

/-- Exhaustiveness covers repeated queries, adaptive choices and early stops. -/
theorem can_iff (k : Nat) (xs : List Input) :
    can k xs = true ↔ ∃ t : Tree, t.depth ≤ k ∧ fits t xs := by
  induction k generalizing xs with
  | zero =>
    rw [can, leaf_iff]
    constructor
    · rintro ⟨b,h⟩; exact ⟨.answer b, Nat.le_refl _, h⟩
    · rintro ⟨(_ | _),h,ht⟩
      · exact ⟨_, ht⟩
      · simp [Tree.depth] at h
  | succ k ih =>
    rw [can, Bool.or_eq_true, leaf_iff, List.any_eq_true]
    constructor
    · rintro (⟨b,h⟩ | ⟨p,_,hb⟩)
      · exact ⟨.answer b, Nat.zero_le _, h⟩
      rw [Bool.and_eq_true, ih, ih] at hb
      obtain ⟨⟨y, hy, fy⟩, ⟨n, hn, fn'⟩⟩ := hb
      exact ⟨.ask p y n, Nat.succ_le_succ (Nat.max_le.mpr ⟨hy, hn⟩), (ask_iff ..).mpr ⟨fy, fn'⟩⟩
    · rintro ⟨t,h,ht⟩
      cases t with
      | answer => exact Or.inl ⟨_, ht⟩
      | ask p y n =>
        obtain ⟨hy,hn⟩ := (ask_iff ..).mp ht
        simp only [Tree.depth, Nat.succ_le_succ_iff, Nat.max_le] at h
        refine Or.inr ⟨p, by cases p <;> simp, ?_⟩
        rw [Bool.and_eq_true, ih, ih]
        exact ⟨⟨y, h.1, hy⟩, ⟨n, h.2, hn⟩⟩

def first (p : Probe) (k : Nat) : Bool :=
  can k (pos p inputs) && can k (neg p inputs)

/-- k counts the questions available *after* the specified first probe. -/
theorem first_iff (p : Probe) (k : Nat) :
    first p k = true ↔ ∃ y n : Tree,
      (Tree.ask p y n).depth ≤ k + 1 ∧ ∀ x, (Tree.ask p y n).eval x = target x := by
  have covers (t : Tree) : (∀ x, t.eval x = target x) ↔ fits t inputs :=
    ⟨fun h x _ => h x, fun h x => h x (covered x)⟩
  rw [first, Bool.and_eq_true, can_iff, can_iff]
  simp only [covers, ask_iff, Tree.depth, Nat.succ_le_succ_iff, Nat.max_le]
  constructor
  · rintro ⟨⟨y, dy, fy⟩, ⟨n, dn, fn'⟩⟩
    exact ⟨y,n,⟨dy,dn⟩,⟨fy,fn'⟩⟩
  · rintro ⟨y,n,⟨dy,dn⟩,⟨fy,fn'⟩⟩
    exact ⟨⟨y, dy, fy⟩, ⟨n, dn, fn'⟩⟩

def worst : Probe → Nat
  | A | D => 4
  | B | C => 3

theorem initial_choice (p : Probe) :
    (∃ y n : Tree, (Tree.ask p y n).depth ≤ worst p ∧
      ∀ x, (Tree.ask p y n).eval x = target x) ∧
    ¬ (∃ y n : Tree, (Tree.ask p y n).depth < worst p ∧
      ∀ x, (Tree.ask p y n).eval x = target x) := by
  have bounds : first p (worst p - 1) = true ∧ first p (worst p - 2) = false := by
    cases p <;> decide +kernel
  obtain ⟨y,n,h,fit⟩ := (first_iff ..).mp bounds.1
  have min : 2 ≤ worst p := by cases p <;> decide
  refine ⟨⟨y,n, by omega, fit⟩, ?_⟩
  rintro ⟨l,r,hlt,ok⟩
  have : first p (worst p - 2) = true := (first_iff ..).mpr ⟨l,r,by omega,ok⟩
  rw [bounds.2] at this
  contradiction

theorem three_optimal :
    (∃ t : Tree, t.depth ≤ 3 ∧ ∀ x, t.eval x = target x) ∧
    ∀ t : Tree, (∀ x, t.eval x = target x) → 3 ≤ t.depth := by
  obtain ⟨y,n,h,fit⟩ := (initial_choice B).1
  refine ⟨⟨.ask B y n, h, fit⟩, ?_⟩
  intro t ok
  cases t with
  | answer b =>
    have e : b = false := ok (false,false,false,false)
    have ne : b = true := ok (true,true,true,true)
    simp [e] at ne
  | ask p l r =>
    have h3 : 3 ≤ worst p := by cases p <;> decide
    exact Nat.le_trans h3 (Nat.le_of_not_lt (fun hlt =>
      (initial_choice p).2 ⟨l,r,hlt,ok⟩))

/-- B and C may be evaluated in parallel. The second round uses at most
one query chosen from the two remaining positions. -/
def paired : Tree :=
  .ask B (.ask C (.answer true) (.ask A (.answer true) (.answer false)))
         (.ask C (.ask D (.answer true) (.answer false)) (.answer false))

theorem paired_correct : paired.depth = 3 ∧ ∀ x, paired.eval x = target x := by
  refine ⟨rfl, ?_⟩
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Horos.Choices
