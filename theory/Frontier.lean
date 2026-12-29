import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

/-! The external obligations of an already bound positive problem.
A support is sufficient. A blocker is inclusion-minimal among sets
meeting every support. Neither notion asserts that an atom is false. -/

namespace Horos
variable {U : Type} [DecidableEq U]

def Hits (F : Finset (Finset U)) (T : Finset U) : Prop :=
  ∀ S ∈ F, ∃ x ∈ S, x ∈ T

def Blocker (F : Finset (Finset U)) (T : Finset U) : Prop :=
  Hits F T ∧ ∀ T' : Finset U, T' ⊂ T → ¬ Hits F T'

variable {F : Finset (Finset U)} {T : Finset U}

omit [DecidableEq U] in
theorem minimal_below {P : Finset U → Prop} {S : Finset U} (h : P S) :
    ∃ R ⊆ S, P R ∧ ∀ R' : Finset U, R' ⊂ R → ¬ P R' := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases m : ∀ R : Finset U, R ⊂ S → ¬ P R
    · exact ⟨S, Finset.Subset.refl _, h, m⟩
    push Not at m
    obtain ⟨R, hR, pR⟩ := m
    obtain ⟨Q, hQ, hmin⟩ := ih R hR pR
    exact ⟨Q, hQ.trans hR.1, hmin⟩

omit [DecidableEq U] in
theorem Hits.exists_blocker (h : Hits F T) : ∃ B ⊆ T, Blocker F B :=
  minimal_below (P := Hits F) h

theorem Blocker.privateSupport (h : Blocker F T) {x : U} (hx : x ∈ T) :
    ∃ S ∈ F, S ∩ T = {x} := by
  have hn := h.2 _ (Finset.erase_ssubset hx)
  unfold Hits at hn
  push Not at hn
  obtain ⟨S, hS, hn⟩ := hn
  have he : ∀ a ∈ S, a ∈ T → a = x := fun a ha ht =>
    by_contra fun ne => hn a ha (Finset.mem_erase.mpr ⟨ne, ht⟩)
  obtain ⟨a, ha, ht⟩ := h.1 S hS
  obtain rfl := he a ha ht
  refine ⟨S, hS, ?_⟩
  ext b
  simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun hb => he b hb.1 hb.2, fun e => e.symm ▸ And.intro ha ht⟩

def Delivers (F : Finset (Finset U)) (D : Finset U) : Prop :=
  ∃ S ∈ F, S ⊆ D

variable [Fintype U]

/-- Extract the inclusion-minimal obligations, not just the shortest ones. -/
noncomputable def frontier (P : Finset U → Prop) : Finset (Finset U) := by
  classical
  exact Finset.univ.powerset.filter (fun S => P S ∧ ∀ S' : Finset U, S' ⊂ S → ¬ P S')

omit [DecidableEq U] in
theorem mem_frontier {P : Finset U → Prop} {S : Finset U} :
    S ∈ frontier P ↔ P S ∧ ∀ T : Finset U, T ⊂ S → ¬ P T := by
  classical
  simp [frontier]

omit [DecidableEq U] in
theorem frontier_exact {P : Finset U → Prop} (mono : Monotone P) (D : Finset U) :
    Delivers (frontier P) D ↔ P D := by
  constructor
  · rintro ⟨S, hS, sub⟩
    exact mono sub (mem_frontier.mp hS).1
  · intro h
    obtain ⟨S, sub, hS⟩ := minimal_below h
    exact ⟨S, mem_frontier.mpr hS, sub⟩

/-- The dual statement covers both degenerate cases: no support, and empty support. -/
theorem blocked_iff {D : Finset U} : Hits F Dᶜ ↔ ¬ Delivers F D := by
  constructor
  · rintro hit ⟨S, mem, sub⟩
    obtain ⟨x, hx, h⟩ := hit S mem
    exact (Finset.mem_compl.mp h) (sub hx)
  · intro no S mem
    by_contra bad
    push Not at bad
    exact no ⟨S, mem, fun x hx => by
      by_contra h
      exact bad x hx (Finset.mem_compl.mpr h)⟩

theorem dual_exact (D : Finset U) :
    Hits (frontier (Hits F)) D ↔ Delivers F D := by
  rw [← compl_compl D, blocked_iff, frontier_exact, compl_compl, blocked_iff, not_not]
  intro A B sub hit S mem
  obtain ⟨x, hx, h⟩ := hit S mem
  exact ⟨x, hx, sub h⟩

theorem dual_twice (F : Finset (Finset U)) :
    frontier (Hits (frontier (Hits F))) = frontier (Delivers F) := by
  rw [show Hits (frontier (Hits F)) = Delivers F from funext fun D => propext (dual_exact D)]

/-- The same independent environment, changing only the availability of x. -/
def Pivotal (F : Finset (Finset U)) (x : U) : Prop :=
  ∃ D : Finset U, ¬ Delivers F D ∧ Delivers F (insert x D)

theorem pivotal_iff (x : U) :
    Pivotal F x ↔ ∃ S ∈ F, ∃ T, Blocker F T ∧ S ∩ T = {x} := by
  constructor
  · rintro ⟨D, no, S, mem, sub⟩
    obtain ⟨B, hB, h⟩ := (blocked_iff.mpr no).exists_blocker
    have eq : ∀ y ∈ S, y ∈ B → y = x := by
      intro y hy hb
      exact (Finset.mem_insert.mp (sub hy)).resolve_right (Finset.mem_compl.mp (hB hb))
    obtain ⟨y, hy, hb⟩ := h.1 S mem
    obtain rfl := eq y hy hb
    refine ⟨S, mem, B, h, ?_⟩
    ext z
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun e => eq z e.1 e.2, fun e => e.symm ▸ And.intro hy hb⟩
  · rintro ⟨S, mem, B, h, inter⟩
    refine ⟨Bᶜ, blocked_iff.mp (by simpa using h.1), S, mem, ?_⟩
    intro y hy
    by_cases b : y ∈ B
    · have e : y ∈ S ∩ B := Finset.mem_inter.mpr ⟨hy, b⟩
      rw [inter, Finset.mem_singleton] at e
      exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_compl.mpr b))

end Horos
