import Network

/-! Extract one inclusion-minimal blocker without enumerating routes.
    The Boolean query must decide reachability under the proposed supplies.
    It does not run a boundary proof search or interpret its silence. -/
namespace Horos.Greedy

variable {U J : Type} [Fintype U] [DecidableEq U]
variable {R : Rules J U} {j : J} {ask : Finset U → Bool}

/-- Test whether releasing x would allow a proof. Keep x blocked exactly in
    that case. The second component counts one oracle call per visit. -/
def scan (ask : Finset U → Bool) : List U → Finset U → Finset U × ℕ
  | [], T => (T, 0)
  | x :: xs, T =>
    let smaller := T.erase x
    let rest := scan ask xs (if ask smallerᶜ then T else smaller)
    (rest.1, rest.2 + 1)

omit [Fintype U] [DecidableEq U] in
private theorem hit_mono {F : Finset (Finset U)} {A B : Finset U}
    (sub : A ⊆ B) (h : Hits F A) : Hits F B := by
  intro S hs
  obtain ⟨x, hx, ha⟩ := h S hs
  exact ⟨x, hx, sub ha⟩

private theorem invariant (answers : ∀ D, ask D = true ↔ R.Reach D j)
    (xs : List U) (T : Finset U) (blocked : Hits (R.routes j) T) :
    let out := scan ask xs T
    out.1 ⊆ T ∧ Hits (R.routes j) out.1 ∧ out.2 = xs.length ∧
      ∀ x ∈ xs, x ∈ out.1 → ¬ Hits (R.routes j) (out.1.erase x) := by
  induction xs generalizing T with
  | nil => exact ⟨Finset.Subset.refl _, blocked, rfl, by simp⟩
  | cons x xs ih =>
    have test : Hits (R.routes j) (T.erase x) ↔ ¬ ask (T.erase x)ᶜ = true := by
      rw [answers, ← Rules.blockage, compl_compl]
    let next := if ask (T.erase x)ᶜ then T else T.erase x
    have split : next ⊆ T ∧ Hits (R.routes j) next ∧
        (x ∈ next → ¬ Hits (R.routes j) (T.erase x)) := by
      unfold next
      split
      · exact ⟨Finset.Subset.refl _, blocked, fun _ h => test.mp h (by assumption)⟩
      · exact ⟨Finset.erase_subset _ _, test.mpr (by assumption), by simp⟩
    obtain ⟨sub, hits, count, rest⟩ := ih next split.2.1
    have sub' := sub.trans split.1
    refine ⟨sub', hits, congrArg Nat.succ count, ?_⟩
    intro y hy hyout
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun h => split.2.2 (sub hyout) (hit_mono (Finset.erase_subset_erase _ sub') h)
    · exact rest y hy hyout

/-- Starting with known non-delivery, scan the unreported items once in
    any duplicate-free order. The initial test is not included in this cost. -/
theorem one_pass (answers : ∀ D, ask D = true ↔ R.Reach D j)
    {D : Finset U} (waiting : ¬ R.Reach D j)
    (order : List U) (once : order.Nodup) (all : order.toFinset = Dᶜ) :
    let out := scan ask order Dᶜ
    out.1 ⊆ Dᶜ ∧ Blocker (R.routes j) out.1 ∧
    out.2 = Dᶜ.card ∧ out.2 ≤ Fintype.card U := by
  obtain ⟨sub, hits, count, essential⟩ :=
    invariant answers order Dᶜ (Rules.blockage.mpr waiting)
  rw [← List.toFinset_card_of_nodup once, all] at count
  refine ⟨sub, ⟨hits, ?_⟩, count, count.trans_le (Finset.card_le_univ _)⟩
  intro W proper hit
  obtain ⟨x, hx, missing⟩ := Finset.exists_of_ssubset proper
  have visit : x ∈ order := List.mem_toFinset.mp (all.symm ▸ sub hx)
  exact essential x visit hx (hit_mono (Finset.subset_erase.mpr ⟨proper.1, missing⟩) hit)

end Horos.Greedy
