import Pullback
import Separation

/-! L2 (Concrete Discriminators, GENERATION_CASES): 5-variable moment pullback
generating an unnamed invariant plus spurious/perturbed controls, 4-site
clash/generation/withdrawal/uniqueness, and an infinite observation barrier. -/
namespace Ipse.GenerationExamples

namespace Moments
open Pullback

structure Point where
  x : ℚ
  y : ℚ
  z : ℚ
  u : ℚ
  v : ℚ

def origin : Point := ⟨0,0,0,0,0⟩

/-- The perturbation affects only the third coordinate on the first branch. -/
def update (d : ℚ) (p : Point) (i : Bool) : Point :=
  if i then
    ⟨p.x+1,p.y,p.z+p.y+d,p.u+2*p.z+p.y,p.v+p.y^2⟩
  else
    ⟨p.x,p.y+1,p.z+p.x,p.u+p.x^2,p.v+2*p.z+p.x⟩

def r (p : Point) := p.u - p.x^2*p.y
def s (p : Point) := p.v - p.x*p.y^2
def h (p : Point) := p.z - p.x*p.y
def targets : Set Point := {p | r p = 0 ∧ s p = 0}

theorem two_origins (p : Point) :
    (r (update 0 p true) - r p) / 2 = h p ∧
    (s (update 0 p false) - s p) / 2 = h p := by
  simp only [r,s,h,update,ite_true,Bool.false_eq_true,ite_false]
  constructor <;> ring

theorem law (p : Point) (i : Bool) :
    h (update 0 p i) = h p ∧
    r (update 0 p i) = r p + (if i then 2*h p else 0) ∧
    s (update 0 p i) = s p + (if i then 0 else 2*h p) := by
  cases i <;> simp only [r,s,h,update,ite_true,Bool.false_eq_true,ite_false] <;>
    exact ⟨by ring,by ring,by ring⟩

theorem necessary_and_sufficient (p : Point) :
    p ∈ safe (update 0) targets ↔ p ∈ targets ∧ h p = 0 := by
  constructor
  · intro ok
    have now : p ∈ targets := ok []
    have next : update 0 p true ∈ targets := ok [true]
    exact ⟨now,by rw [← (two_origins p).1,next.1,now.1]; simp⟩
  · intro ok
    have keep : stays (update 0) {q | q ∈ targets ∧ h q = 0} := by
      rintro q ⟨⟨u,v⟩,z⟩ i
      obtain ⟨a,b,c⟩ := law q i
      exact ⟨⟨by simp [b,u,z],by simp [c,v,z]⟩,a.trans z⟩
    exact fun w => (along _ keep ok w).1

theorem both_goals (w : List Bool) : w.foldl (update 0) origin ∈ targets :=
  (necessary_and_sufficient origin).mpr (by norm_num [origin,targets,r,s,h]) w

/-- A counterexample to preservation is not necessarily reachable. -/
theorem spurious :
    ∃ p ∈ targets, update 0 p true ∉ targets ∧ p ∉ forward (update 0) {origin} := by
  refine ⟨⟨0,0,1,0,0⟩,by norm_num [targets,r,s],by norm_num [update,targets,r,s],?_⟩
  rintro ⟨q,hq,w,e⟩
  have eq : q = origin := hq
  subst q
  have bad := both_goals (w ++ [true])
  rw [List.foldl_append,e] at bad
  norm_num [update,targets,r,s] at bad

theorem changed : [true,true].foldl (update 1) origin ∉ targets := by
  norm_num [origin,update,targets,r,s]

end Moments

namespace Four
open Conditions
inductive Site where | a | b | c | d
open Site

def read : Site → Bool
  | a | b => false
  | c | d => true

def move : Site → Site
  | b => c
  | x => x

def request (t : Prop) (I : Set Site) : Prop :=
  a ∈ I ∧ d ∉ I ∧ (t → b ∈ I → c ∈ I)

theorem clash {Z : Type} {π : Site → Z} {I : Set Site} (ok : request True I)
    (agrees : Respects π I) : π a ≠ π b ∨ π c ≠ π d := by
  by_cases eq : π a = π b
  · exact .inr (fun cd => ok.2.1 ((agrees _ _ cd).mp
      (ok.2.2 trivial ((agrees _ _ eq).mp ok.1))))
  · exact .inl eq

theorem insufficient : ¬ ∃ I, request True I ∧ Respects read I := by
  rintro ⟨_,ok,reads⟩
  exact (clash ok reads).elim (fun f => f rfl) (fun f => f rfl)

theorem generated : ∃ I, request True I ∧ Respects (read ∘ move) I :=
  ⟨{x | read (move x) = false},⟨rfl,(Ne.symm Bool.false_ne_true),fun _ h => ((Ne.symm Bool.false_ne_true) h).elim⟩,
    fun _ _ e => iff_of_eq (congrArg (· = false) e)⟩

theorem withdrawn : ∃ I, request False I ∧ Respects read I :=
  ⟨{x | read x = false},⟨rfl,(Ne.symm Bool.false_ne_true),fun h => h.elim⟩,
    fun _ _ e => iff_of_eq (congrArg (· = false) e)⟩

theorem forced {I : Set Site} (ok : request True I)
    (full : Respects (fun x n => read (move^[n] x)) I) : I = {a} := by
  have cd : c ∈ I ↔ d ∈ I := full c d (by
    funext n
    change read (move^[n] c) = read (move^[n] d)
    rw [Function.iterate_fixed (show move c = c from rfl),
      Function.iterate_fixed (show move d = d from rfl)]
    rfl)
  have nc : c ∉ I := fun h => ok.2.1 (cd.mp h)
  have nb : b ∉ I := fun h => nc (ok.2.2 trivial h)
  ext x
  cases x <;> simp [ok.1,ok.2.1,nb,nc]

end Four

namespace Infinite

def obs (n k : ℕ) : Prop := n - k = 1

theorem all_reads (n : ℕ) : (∀ k, ¬ obs n k) ↔ n = 0 := by
  unfold obs
  exact ⟨fun h => by have := h (n-1); omega,fun e k => by omega⟩

theorem no_finite (T : Finset ℕ) : ∃ n ≠ 0, ∀ k ∈ T, obs n k ↔ obs 0 k := by
  refine ⟨T.sup id + 2,by omega,?_⟩
  intro k hk
  have le : k ≤ T.sup id := Finset.le_sup (f := id) hk
  unfold obs
  omega

end Infinite
end Ipse.GenerationExamples
