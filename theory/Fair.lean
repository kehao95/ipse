import Cost

/-! Asynchronous relaxation of proof-tree prices. The rules and available
materials stay fixed. There is no bound on message delay or tie-breaking. -/

namespace Horos.Rules

variable {J U : Type} (R : Rules J U) (D : Finset U)

/-- A missing quote is infinity. Each finite quote carries a proof.
Only individual leaves and joins need eventually be processed or beaten. -/
structure Fair (quote : ℕ → J → Option ℕ) : Prop where
  backed : ∀ {t j c}, quote t j = some c → R.Tree D j c
  keep : ∀ {t j c}, quote t j = some c → ∃ d ≤ c, quote (t+1) j = some d
  base : ∀ {a S x}, R.leaf a S x → S ⊆ D → ∃ t c, c ≤ x ∧ quote t a = some c
  join : ∀ {a b j k t x y}, R.join a b j k →
    quote t a = some x → quote t b = some y →
    ∃ s ≥ t, ∃ c ≤ x + y + k, quote s j = some c

variable {R D} {quote : ℕ → J → Option ℕ} {j : J} {c t s : ℕ}

theorem Fair.later (h : R.Fair D quote) (q : quote t j = some c) (le : t ≤ s) :
    ∃ d ≤ c, quote s j = some d := by
  induction s, le using Nat.le_induction with
  | base => exact ⟨c, le_rfl, q⟩
  | succ _ _ ih =>
    obtain ⟨_, bound, qt⟩ := ih
    obtain ⟨d, hd, qd⟩ := h.keep qt
    exact ⟨d, hd.trans bound, qd⟩

/-- Two offers need not arrive together. At the later time they have
both persisted or improved, so fairness for that *one* join suffices. -/
theorem Fair.eventual (h : R.Fair D quote) (tree : R.Tree D j c) :
    ∃ d ≤ c, ∃ t, quote t j = some d := by
  let seen := fun a x => ∃ t, quote t a = some x
  have seed : ∀ {a S x}, R.leaf a S x → S ⊆ D → ∃ y ≤ x, seen a y := by
    intro a S x r sub
    obtain ⟨u, y, hy, q⟩ := h.base r sub
    exact ⟨y, hy, u, q⟩
  have combine : ∀ {a b g k x y}, R.join a b g k → seen a x → seen b y →
      ∃ z ≤ x + y + k, seen g z := by
    rintro a b g k x y r ⟨u, qx⟩ ⟨v, qy⟩
    obtain ⟨x', hx, px⟩ := h.later qx (le_max_left u v)
    obtain ⟨y', hy, py⟩ := h.later qy (le_max_right u v)
    obtain ⟨w, _, z, hz, qz⟩ := h.join r px py
    exact ⟨z, by omega, w, qz⟩
  obtain ⟨d, hd, q, _⟩ := settled (price := seen)
    (fun e => h.backed e.choose_spec) seed combine tree
  exact ⟨d, hd, q⟩

theorem Fair.pointwise (h : R.Fair D quote) (j : J) :
    ∃ N, ∀ n ≥ N, ∀ c, quote n j = some c ↔ Cheapest (R.Tree D j) c := by
  classical
  by_cases hr : ∃ c, R.Tree D j c
  · obtain ⟨d, hd, N, q⟩ := h.eventual (Nat.find_spec hr)
    refine ⟨N, ?_⟩
    intro n hn c
    obtain ⟨e, he, qe⟩ := h.later q hn
    have least : Cheapest (R.Tree D j) e :=
      ⟨h.backed qe, fun _ proof => he.trans (hd.trans (Nat.find_min' hr proof))⟩
    rw [qe, Option.some.injEq]
    exact ⟨fun eq => eq ▸ least, fun hc => le_antisymm (least.2 _ hc.1) (hc.2 _ least.1)⟩
  · exact ⟨0, fun _ _ c =>
      ⟨fun q => (hr ⟨c, h.backed q⟩).elim, fun hc => (hr ⟨c, hc.1⟩).elim⟩⟩

theorem Fair.uniform [Fintype J] (h : R.Fair D quote) :
    ∃ N, ∀ n ≥ N, ∀ j c, quote n j = some c ↔ Cheapest (R.Tree D j) c := by
  choose time stable using h.pointwise
  refine ⟨Finset.univ.sup time, ?_⟩
  exact fun n hn j => stable j n ((Finset.le_sup (f := time) (Finset.mem_univ j)).trans hn)

end Horos.Rules
