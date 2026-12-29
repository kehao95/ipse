import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! L2 (Pullback & Invariants, GENERATION_CASES Props 1–2): extremal invariant
sandwich over arbitrary finite words, and finite-dimensional linear pullback
closure over a field (termination bound, zero-locus exactness, joint union). -/
namespace Ipse.Pullback
variable {X A : Type} (T : X → A → X) (S G : Set X)

def forward : Set X := {y | ∃ x ∈ S, ∃ w : List A, w.foldl T x = y}
def safe : Set X := {x | ∀ w : List A, w.foldl T x ∈ G}
def stays (I : Set X) : Prop := ∀ x ∈ I, ∀ a, T x a ∈ I
def middle (I : Set X) : Prop := S ⊆ I ∧ stays T I ∧ I ⊆ G

theorem along {I : Set X} (h : stays T I) {x : X} (hx : x ∈ I) (w : List A) :
    w.foldl T x ∈ I := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (h x hx a)

theorem sandwich {I : Set X} (h : middle T S G I) :
    forward T S ⊆ I ∧ I ⊆ safe T G := by
  constructor
  · rintro _ ⟨x,hx,w,rfl⟩
    exact along T h.2.1 (h.1 hx) w
  · exact fun _ hx w => h.2.2 (along T h.2.1 hx w)

theorem extremal :
    (∃ I, middle T S G I) ↔ forward T S ⊆ G :=
  ⟨fun ⟨_,h⟩ => (sandwich T S G h).1.trans h.2.2, fun ok =>
    ⟨forward T S,fun x hx => ⟨x,hx,[],rfl⟩,by
      rintro _ ⟨x,hx,w,rfl⟩ a
      exact ⟨x,hx,w ++ [a],by simp⟩,ok⟩⟩

theorem endpoints : forward T S ⊆ G ↔ S ⊆ safe T G := by
  constructor
  · exact fun ok x hx w => ok ⟨x,hx,w,rfl⟩
  · rintro ok _ ⟨x,hx,w,rfl⟩
    exact ok hx w

theorem solutions (h : forward T S ⊆ G) :
    middle T S G (forward T S) ∧ middle T S G (safe T G) := by
  refine ⟨⟨fun x hx => ⟨x,hx,[],rfl⟩,?_,h⟩, (endpoints T S G).mp h,?_,?_⟩
  · rintro _ ⟨x,hx,w,rfl⟩ a
    exact ⟨x,hx,w ++ [a],by simp⟩
  · exact fun x hx a w => hx (a :: w)
  · exact fun _ hx => hx []

noncomputable section
open Submodule Module
variable {K : Type} [Field K] (g : Set (X → K))

def pull (w : List A) (f : X → K) : X → K := fun x => f (w.foldl T x)
def stage (n : ℕ) : Submodule K (X → K) :=
  span K {f | ∃ h ∈ g, ∃ w : List A, w.length ≤ n ∧ pull T w h = f}
def orbit : Submodule K (X → K) :=
  span K {f | ∃ h ∈ g, ∃ w : List A, pull T w h = f}

theorem zero_stage : stage T g 0 = span K g := by
  apply congrArg (span K)
  ext f
  have e : ∀ h : X → K, pull T [] h = h := fun _ => rfl
  simp [e]

theorem inside (n : ℕ) : stage T g n ≤ orbit T g := by
  apply span_mono
  rintro _ ⟨h,hh,w,_,rfl⟩
  exact ⟨h,hh,w,rfl⟩

theorem step_le (n : ℕ) (W : Submodule K (X → K)) :
    stage T g (n+1) ≤ W ↔ stage T g n ≤ W ∧
      ∀ a f, f ∈ stage T g n → pull T [a] f ∈ W := by
  constructor
  · intro sub
    constructor
    · apply le_trans _ sub
      apply span_mono
      rintro _ ⟨h,hh,w,l,rfl⟩
      exact ⟨h,hh,w,Nat.le_succ_of_le l,rfl⟩
    · intro a f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨h,hh,w,l,rfl⟩ := hf
        exact sub (subset_span ⟨h,hh,a :: w,Nat.succ_le_succ l,rfl⟩)
      | zero => exact W.zero_mem
      | add f h _ _ lf lh => exact W.add_mem lf lh
      | smul c h _ lh => exact W.smul_mem c lh
  · rintro ⟨sub,closed⟩
    apply span_le.mpr
    rintro _ ⟨h,hh,(_|⟨a,w⟩),l,rfl⟩
    · exact sub (subset_span ⟨h,hh,[],Nat.zero_le _,rfl⟩)
    · exact closed a (pull T w h) (subset_span ⟨h,hh,w,Nat.le_of_succ_le_succ l,rfl⟩)

theorem stable {n : ℕ} (eq : stage T g (n+1) = stage T g n) :
    stage T g n = orbit T g := by
  refine le_antisymm (inside T g n) (span_le.mpr ?_)
  rintro _ ⟨h,hh,w,rfl⟩
  induction w with
  | nil => exact subset_span ⟨h,hh,[],Nat.zero_le _,rfl⟩
  | cons a w ih => exact ((step_le T g n _).mp eq.le).2 a _ ih

theorem dimension_bound [FiniteDimensional K (orbit T g)] :
    ∃ n ≤ finrank K (orbit T g) - finrank K (stage T g 0),
      stage T g n = orbit T g := by
  let d := finrank K (orbit T g) - finrank K (stage T g 0)
  have rise (n : ℕ) : (∃ m ≤ n, stage T g m = orbit T g) ∨
      finrank K (stage T g 0) + n ≤ finrank K (stage T g n) := by
    induction n with
    | zero => exact .inr (le_refl _)
    | succ n ih =>
      rcases ih with ⟨m,l,e⟩ | r
      · exact .inl ⟨m,Nat.le_succ_of_le l,e⟩
      by_cases e : stage T g (n+1) = stage T g n
      · exact .inl ⟨n,Nat.le_succ _,stable T g e⟩
      have := Submodule.finiteDimensional_of_le (inside T g (n+1))
      have sub := ((step_le T g n _).mp le_rfl).1
      exact .inr (Nat.lt_of_le_of_lt r (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne sub (Ne.symm e))))
  rcases rise d with done | r
  · exact done
  · exact ⟨d,le_rfl,Submodule.eq_of_le_of_finrank_le (inside T g d) (by dsimp [d] at r ⊢; omega)⟩

def zeros {K : Type} [Zero K] (g : Set (X → K)) : Set X := {x | ∀ f ∈ g, f x = 0}

theorem exact_safe : zeros (orbit T g : Set (X → K)) = safe T (zeros g) := by
  ext x
  constructor
  · intro h w f hf
    exact h _ (subset_span ⟨f,hf,w,rfl⟩)
  · intro h f hf
    change f ∈ orbit T g at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨u,hu,w,rfl⟩ := hf
      exact h w u hu
    | zero => rfl
    | add f u _ _ a b => simp [a,b]
    | smul c u _ b => simp [b]

theorem joint (g' : Set (X → K)) : orbit T (g ∪ g') = orbit T g ⊔ orbit T g' := by
  unfold orbit
  rw [← span_union]
  apply congrArg (span K)
  ext
  simp only [Set.mem_ofPred_eq,Set.mem_union]
  exact ⟨fun ⟨f,h,w,eq⟩ => h.imp (fun a => ⟨f,a,w,eq⟩) (fun b => ⟨f,b,w,eq⟩),
    fun h => h.elim (fun ⟨f,a,w,e⟩ => ⟨f,.inl a,w,e⟩)
      (fun ⟨f,b,w,e⟩ => ⟨f,.inr b,w,e⟩)⟩
end
end Ipse.Pullback
