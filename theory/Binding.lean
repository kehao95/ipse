import Mathlib.Logic.Function.Basic
import Discovery

/-! EVOLUTION §7. Two arms use the same intermediate object. Propagate it into
every remaining obligation. The final example has three allowed index pairs. -/
namespace Horos.Binding

variable {X Z : Type} (pair : X → X → Z)

section Meet
variable {I K : Type} (P : I → X → Prop) (Q : K → X → Prop)

def Left (i : I) (a : X) (z : Z) : Prop := ∃ u, z = pair a u ∧ P i u
def Right (j : K) (z : Z) (b : X) : Prop := ∃ v, z = pair v b ∧ Q j v

/-- Keep both route choices. Refinement.under propagates the same constructed
object into any further requirements on the triple. -/
def meet (a b : X) :
    Refinement
      (fun (i, j, z) => Left pair P i a z ∧ Right pair Q j z b)
      (fun (i, j) => P i b ∧ Q j a) where
  build ij := (ij.1, ij.2, pair a b)
  sound _ h := ⟨⟨b, rfl, h.1⟩, ⟨a, rfl, h.2⟩⟩

variable {pair P Q} {a b : X} {z : Z} {i : I} {j : K}

/-- Matching the two arms forces the hidden arguments, even before P,Q are proved. -/
theorem forced (inj : Function.Injective2 pair) {u v : X}
    (l : z = pair a u) (r : z = pair v b) : v = a ∧ u = b ∧ z = pair a b := by
  obtain ⟨av, ub⟩ := inj (l.symm.trans r)
  exact ⟨av.symm, ub, ub ▸ l⟩

theorem joint (inj : Function.Injective2 pair)
    (l : Left pair P i a z) (r : Right pair Q j z b) :
    z = pair a b ∧ P i b ∧ Q j a := by
  obtain ⟨u, lu, pu⟩ := l
  obtain ⟨v, rv, qv⟩ := r
  obtain ⟨va, ub, eq⟩ := forced inj lu rv
  exact ⟨eq, ub ▸ pu, va ▸ qv⟩

theorem meet_exact (inj : Function.Injective2 pair) :
    (meet pair P Q a b).Exact := by
  rintro ⟨i, j, z⟩ ⟨l, r⟩
  obtain ⟨eq, p, q⟩ := joint inj l r
  subst z
  exact ⟨(i, j), ⟨p, q⟩, rfl⟩

end Meet

variable (P Q : Bool → X → Prop)

inductive Allowed : Bool → Bool → Prop
  | first : Allowed false false
  | cross : Allowed true false
  | last : Allowed true true

/-- A derivation records the chosen route and shared object. -/
inductive Delivery (a b : X) : Type
  | via (i j : Bool) (z : Z) :
      Allowed i j → Left pair P i a z → Right pair Q j z b → Delivery a b

variable {pair P Q} {a b : X} {i j : Bool}

def synthesize (pair : X → X → Z) (route : Allowed i j)
    (p : P i b) (q : Q j a) : Delivery pair P Q a b :=
  let arms := (meet pair P Q a b).sound (i, j) ⟨p, q⟩
  .via i j (pair a b) route arms.1 arms.2

/-- A = P₁(b), B = Q₁(a), C = P₂(b), D = Q₂(a). -/
theorem delivery_iff (inj : Function.Injective2 pair) :
    Nonempty (Delivery pair P Q a b) ↔
      (P false b ∧ Q false a) ∨ (Q false a ∧ P true b) ∨ (P true b ∧ Q true a) := by
  constructor
  · rintro ⟨⟨i, j, z, route, l, r⟩⟩
    have keep := ((meet pair P Q a b).exact_iff.mp (meet_exact inj))
      (fun (s, t, _) => Allowed s t)
    obtain ⟨⟨i', j'⟩, ⟨p, q⟩, rule⟩ := keep.mp ⟨(i, j, z), ⟨l, r⟩, route⟩
    cases rule with
    | first => exact .inl ⟨p, q⟩
    | cross => exact .inr (.inl ⟨q, p⟩)
    | last => exact .inr (.inr ⟨p, q⟩)
  · rintro (⟨p,q⟩ | ⟨q,p⟩ | ⟨p,q⟩)
    · exact ⟨synthesize pair .first p q⟩
    · exact ⟨synthesize pair .cross p q⟩
    · exact ⟨synthesize pair .last p q⟩

/-- Every arm has a solution, but the two arms require incompatible objects. -/
theorem split_fails :
    let request := fun (_ : Bool) (x : Bool) => x = true
    (∀ i, ∃ z, Left Prod.mk request i false z) ∧
    (∀ j, ∃ z, Right Prod.mk request j z false) ∧
    ¬ Nonempty (Delivery Prod.mk request request false false) := by
  intro request
  refine ⟨fun _ => ⟨(false, true), true, rfl, rfl⟩,
    fun _ => ⟨(true, false), true, rfl, rfl⟩, ?_⟩
  have inj : Function.Injective2 (@Prod.mk Bool Bool) := fun _ _ _ _ e => Prod.mk.inj e
  simp [delivery_iff inj, request]

/-- A constant constructor hides incompatible arguments. The propagated
obligations suffice, but they miss a valid solution of the original join. -/
theorem noninjective_loss :
    let request := fun (_ : Unit) (x : Bool) => x = true
    ¬ (meet (fun _ _ => ()) request request false false).Exact := by
  intro _ exactness
  obtain ⟨_, ⟨h, _⟩, _⟩ := exactness ((), (), ())
    ⟨⟨true, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
  exact Bool.false_ne_true h

end Horos.Binding
