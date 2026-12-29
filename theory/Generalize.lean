import Mathlib.Data.Fin.Basic

/-! L2 (Anti-Unification, GENERATION_CASES Prop 3): sorted first-order free
terms, row recovery, most-specific common pattern, and renaming uniqueness.
Reasons classically over column equality without adding a syntactic oracle. -/
namespace Ipse.Generalize

structure Signature where
  Ty : Type
  Op : Ty → Type
  arity : {s : Ty} → Op s → ℕ
  arg : {s : Ty} → (op : Op s) → Fin (arity op) → Ty

inductive Term (L : Signature) (V : L.Ty → Type) : L.Ty → Type where
  | var {s} (v : V s) : Term L V s
  | node {s} (k : L.Op s) (f : ∀ j, Term L V (L.arg k j)) : Term L V s

variable {L : Signature} {I : Type} {s : L.Ty} {V W : L.Ty → Type}
abbrev Ground (L : Signature) := Term L (fun _ => Empty)
abbrev Column (L : Signature) (I : Type) (s : L.Ty) := I → Ground L s

def plug (σ : ∀ s, V s → Term L W s) : ∀ {s}, Term L V s → Term L W s
  | _, .var v => σ _ v
  | _, .node k f => .node k fun j => plug σ (f j)

open Classical in
private noncomputable def walk : ∀ {s}, Ground L s → Column L I s → Term L (Column L I) s
  | _, .var v, _ => nomatch v
  | _, .node k f, c =>
    if h : ∃ g : I → ∀ j, Ground L (L.arg k j), ∀ i, c i = .node k (g i)
    then .node k (fun j => walk (f j) (fun i => h.choose i j))
    else .var c

noncomputable def common (i₀ : I) (c : Column L I s) := walk (c i₀) c

theorem common_node (i₀ : I) (k : L.Op s) (g : I → ∀ j, Ground L (L.arg k j)) :
    common i₀ (fun i => Term.node k (g i)) =
      Term.node k (fun j => common i₀ (fun i => g i j)) := by
  have h : ∃ f : I → ∀ j, Ground L (L.arg k j),
      ∀ i, Term.node k (g i) = Term.node k (f i) := ⟨g,fun _ => rfl⟩
  have eq : h.choose = g := by
    funext i
    exact eq_of_heq (Term.node.inj (h.choose_spec i).symm).2
  unfold common
  rw [walk, dite_eq_left h, eq]

/-- Recover every row by the same substitution wherever a column is repeated. -/
theorem recover (i₀ i : I) (c : Column L I s) :
    plug (fun _ v => v i) (common i₀ c) = c i := by
  unfold common
  generalize e : c i₀ = t
  induction t with
  | var v => contradiction
  | node k f ih =>
    rw [walk]
    split
    next h =>
      rw [plug, h.choose_spec i]
      congr 1
      funext j
      have eq := eq_of_heq (Term.node.inj ((h.choose_spec i₀).symm.trans e)).2
      exact ih j _ (congrFun eq j)
    next => rfl

/-- Every other pattern admitting the same rows specializes to this one. -/
theorem most_specific (i₀ : I) (c : Column L I s) (p : Term L V s)
    (σ : I → ∀ t, V t → Ground L t) (ok : ∀ i, plug (σ i) p = c i) :
    plug (fun t v => common i₀ (fun i => σ i t v)) p = common i₀ c := by
  induction p with
  | var v =>
    rw [show c = fun i => σ i _ v from (funext ok).symm]
    rfl
  | node k f ih =>
    rw [show c = fun i => Term.node k (fun j => plug (σ i) (f j)) from (funext ok).symm]
    rw [common_node,plug]
    congr 1
    funext j
    exact ih j _ (fun _ => rfl)

/-- The two substitutions restrict to inverse variable renamings on all
occurring variables. No assertion about unused variables in the signature. -/
def Renames (σ : ∀ t, V t → Term L W t) (τ : ∀ t, W t → Term L V t) :
    ∀ {t}, Term L V t → Prop
  | t, .var v => ∃ w, σ t v = .var w ∧ τ t w = .var v
  | _, .node _ f => ∀ j, Renames σ τ (f j)

theorem inverse (σ : ∀ t, V t → Term L W t) (τ : ∀ t, W t → Term L V t)
    (p : Term L V s) (h : plug τ (plug σ p) = p) : Renames σ τ p := by
  induction p with
  | @var t v =>
    rw [plug] at h
    cases e : σ t v with
    | var w => exact ⟨w,e,by rw [e] at h; exact h⟩
    | node k f => rw [e,plug] at h; contradiction
  | node k f ih =>
    rw [plug,plug] at h
    have eq := eq_of_heq (Term.node.inj h).2
    exact fun j => ih j (congrFun eq j)

end Ipse.Generalize
