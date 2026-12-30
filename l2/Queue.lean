import Layers

/-! One FIFO cursor, no target. The processed prefix is retained in reverse
order. Earlier arrivals can be used again every time another packet arrives. -/
namespace Ipse.L2.Fifo
open Calculus Calculus.Judgment Generation.Pairing ProofSpace

structure Queue where
  seen : List Material
  pending : List Material

def Queue.has (q : Queue) (x : Material) : Prop := x ∈ q.seen ∨ x ∈ q.pending

def offer (s : Sig) (i : Nat) : List Material :=
  match instanceAt s i with
  | some e => [packet e e.inputs]
  | none => []

def meet : Material → Material → List Material
  | .need e want rest, .fact x => if want = x then [packet e rest] else []
  | _, _ => []

def pairs (a : Material) (seen : List Material) : List Material :=
  (a :: seen).flatMap fun b => meet a b ++ meet b a

def tick (q : Queue) (fresh : List Material) : Queue :=
  match q.pending with
  | [] => ⟨q.seen, fresh⟩
  | a :: tail => ⟨a :: q.seen, tail ++ fresh ++ pairs a q.seen⟩

-- Even an empty pending list cannot stop the enumeration of rule addresses.
def run (s : Sig) : Nat → Queue
  | 0 => ⟨[], [.unit, .fact (valid [])]⟩
  | i+1 => tick (run s i) (offer s i)

variable {s : Sig} {i n : Nat} {x a b : Material} {q : Queue}

private theorem offered : x ∈ offer s i ↔ x ∈ launch s i := by
  unfold offer launch
  cases instanceAt s i <;> simp

private theorem met : x ∈ meet a b ↔ x ∈ join a b := by
  cases a <;> cases b <;> simp [meet, join]
  split <;> simp_all

private theorem paired {l : List Material} :
    x ∈ pairs a l ↔ ∃ b ∈ a :: l, x ∈ join a b ∨ x ∈ join b a := by
  simp only [pairs, List.mem_flatMap, List.mem_append, met]

private theorem keep (f : List Material) (h : q.has x) : (tick q f).has x := by
  unfold Queue.has at *
  unfold tick
  split <;> simp_all; tauto

private theorem seen_keep (f : List Material) (h : x ∈ q.seen) :
    x ∈ (tick q f).seen := by
  unfold tick
  split <;> simp [h]

-- FIFO fairness follows from the length of a finite prefix, with no
-- hypothesis about the number of later arrivals.
private theorem consume {l r : List Material}
    (h : (run s i).pending = l ++ x :: r) :
    x ∈ (run s (i + l.length + 1)).seen := by
  induction l generalizing i r with
  | nil => simp [run, tick, h]
  | cons a l ih =>
    have step : (run s (i+1)).pending =
        l ++ x :: (r ++ offer s i ++ pairs a (run s i).seen) := by
      simp [run, tick, h, List.append_assoc]
    rw [List.length_cons, show i + (l.length + 1) + 1 = i + 1 + l.length + 1 by omega]
    exact ih step

theorem processed (h : (run s i).has x) : ∃ n, x ∈ (run s n).seen := by
  rcases h with h | h
  · exact ⟨i,h⟩
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp h
  exact ⟨_,consume e⟩

private theorem together (h : a ∈ (run s i).seen) (k : b ∈ (run s i).seen)
    (j : x ∈ join a b) : (run s i).has x := by
  induction i with
  | zero => simp [run] at h
  | succ i ih =>
    simp only [run, tick] at h k ⊢
    cases e : (run s i).pending with
    | nil =>
      rw [e] at h k
      simpa [tick, e] using keep (offer s i) (ih h k)
    | cons y ys =>
      rw [e] at h k
      change a ∈ y :: (run s i).seen at h
      change b ∈ y :: (run s i).seen at k
      rcases List.mem_cons.mp h with rfl | ha
      · exact Or.inr (List.mem_append_right _ (paired.mpr ⟨b,k,.inl j⟩))
      rcases List.mem_cons.mp k with rfl | hb
      · exact Or.inr (List.mem_append_right _ (paired.mpr ⟨a,h,.inr j⟩))
      simpa [tick, e] using keep (offer s i) (ih ha hb)

private theorem sound (h : (run s i).has x) : x ∈ layer s i := by
  induction i generalizing x with
  | zero => simpa [Queue.has, run, layer, initial] using h
  | succ i ih =>
    have old {y} (hy : (run s i).has y) : y ∈ layer s (i+1) :=
      grows s (Nat.le_succ i) (ih hy)
    have fresh (hy : x ∈ offer s i) : x ∈ layer s (i+1) :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (offered.mp hy))
    rw [run, tick] at h
    split at h
    · exact h.elim (fun p => old (.inl p)) fresh
    · rename_i a tail he
      have prev {y} (p : y ∈ a :: (run s i).seen) : (run s i).has y := by
        simp [Queue.has, he] at *
        tauto
      rcases h with h | h
      · exact old (prev h)
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact old (.inr (by rw [he]; exact List.mem_cons_of_mem _ h))
        exact fresh h
      obtain ⟨b,hb,j⟩ := paired.mp h
      have ha := ih (prev (List.mem_cons_self (a := a)))
      have h' := ih (prev hb)
      apply Finset.mem_union_right
      rcases j with j | j
      · exact Finset.mem_biUnion.mpr ⟨_,ha,Finset.mem_biUnion.mpr ⟨_,h',j⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨_,h',Finset.mem_biUnion.mpr ⟨_,ha,j⟩⟩

private theorem later (h : x ∈ (run s i).seen) (hi : i ≤ n) : x ∈ (run s n).seen := by
  induction n, hi using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact seen_keep (offer s n) ih

private theorem complete (h : x ∈ layer s n) : ∃ i, (run s i).has x := by
  induction n generalizing x with
  | zero => exact ⟨0,by simpa [Queue.has, run, layer, initial] using h⟩
  | succ n ih =>
    simp only [layer, advance, Finset.mem_union, Finset.mem_biUnion] at h
    rcases h with (h | h) | ⟨a,ha,b,hb,j⟩
    · exact ih h
    · refine ⟨n+1, .inr ?_⟩
      have e := offered.mpr h
      rw [run, tick]
      split <;> simp [e]
    obtain ⟨_,ha⟩ := ih ha
    obtain ⟨_,hb⟩ := ih hb
    obtain ⟨i,hi⟩ := processed ha
    obtain ⟨k,hk⟩ := processed hb
    exact ⟨max i k,together (later hi (le_max_left _ _)) (later hk (le_max_right _ _)) j⟩

theorem same_network : (∃ i, (run s i).has x) ↔ ∃ n, x ∈ layer s n :=
  ⟨fun ⟨i,h⟩ => ⟨i,sound h⟩, fun ⟨_,h⟩ => complete h⟩

theorem readout {g : Ctx} {t j : Term} :
    (∃ i, (run s i).has (.fact (answer s g t j))) ↔ Derives (answer s g t j) :=
  same_network.trans same_proof

end Ipse.L2.Fifo
