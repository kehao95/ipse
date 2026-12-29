import Closure

/-! The executable union is specified pointwise. The finite layer is an
observation of that union, never a negative decision about its complement. -/
namespace Ipse.L2
open Calculus Calculus.Term Calculus.Judgment Generation Generation.Pairing ProofSpace

def launch (s : Sig) (i : Nat) : Finset Material :=
  match instanceAt s i with
  | some e => {packet e e.inputs}
  | none => ∅

def join : Material → Material → Finset Material
  | .need e want rest, .fact x => if want = x then {packet e rest} else ∅
  | _, _ => ∅

def initial : Finset Material := {.unit, .fact (valid [])}

def advance (s : Sig) (i : Nat) (D : Finset Material) : Finset Material :=
  D ∪ launch s i ∪ D.biUnion (fun a => D.biUnion (join a))

def layer (s : Sig) : Nat → Finset Material
  | 0 => initial
  | n+1 => advance s n (layer s n)

variable {s : Sig} {n : Nat} {p : Material}

theorem grows (s : Sig) : Monotone (layer s) := by
  apply monotone_nat_of_le_succ
  intro i a h
  exact Finset.mem_union_left _ (Finset.mem_union_left _ h)

private theorem seeds_ok (hp : p ∈ initial) : Available (law s) start p := by
  simp [initial] at hp
  rcases hp with rfl | rfl
  · exact ⟨0,.input trivial⟩
  · exact ⟨0,.input rfl⟩

private theorem step_ok {D : Finset Material}
    (ih : ∀ {x}, x ∈ D → Available (law s) start x)
    (hp : p ∈ advance s n D) : Available (law s) start p := by
  simp only [advance,Finset.mem_union,Finset.mem_biUnion] at hp
  rcases hp with (old | new) | ⟨a,ha,b,hb,j⟩
  · exact ih old
  · cases h : instanceAt s n with
    | none => simp [launch,h] at new
    | some e =>
      simp [launch,h] at new
      subst p
      have u : Available (law s) start .unit := ⟨0,.input trivial⟩
      exact Local.Can.meet (.launch ((index_iff s e).mp ⟨n,h⟩)) u u
  · cases a <;> cases b <;> simp [join] at j
    split at j
    · simp at j
      subst_vars
      exact Local.Can.meet .use (ih ha) (ih hb)
    · simp at j

private theorem sound (hp : p ∈ layer s n) : Available (law s) start p := by
  induction n generalizing p with
  | zero => exact seeds_ok hp
  | succ n ih => exact step_ok (fun h => ih h) hp

/-- A finite positive witness need not materialize all unrelated indices.
It has the same local law and never supplies a fact directly. -/
def trace (s : Sig) : List Nat → Finset Material
  | [] => initial
  | i :: xs => advance s i (trace s xs)

theorem trace_ok {xs : List Nat} (hp : p ∈ trace s xs) : Available (law s) start p := by
  induction xs generalizing p with
  | nil => exact seeds_ok hp
  | cons i xs ih => exact step_ok (fun h => ih h) hp

theorem prefix_eq (s : Sig) (n : Nat) :
    trace s (List.range n).reverse = layer s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,trace,ih,layer]

private theorem complete (h : Available (law s) start p) : ∃ n, p ∈ layer s n := by
  obtain ⟨_,d⟩ := h
  induction d with
  | @input p _ h =>
    refine ⟨0,?_⟩
    cases p <;> simp_all [Pairing.initial, start, layer, initial]
  | meet r _ _ ih jh =>
    cases r with
    | @launch e ok =>
      obtain ⟨i,h⟩ := (index_iff s e).mpr ok
      exact ⟨i+1, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [launch,h]))⟩
    | @use e a rest =>
      obtain ⟨i,h⟩ := ih
      obtain ⟨j,k⟩ := jh
      refine ⟨max i j+1,Finset.mem_union_right _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨_,grows s (le_max_left i j) h,
        Finset.mem_biUnion.mpr ⟨_,grows s (le_max_right i j) k,by simp [join]⟩⟩

theorem packet_iff :
    (∃ n, p ∈ layer s n) ↔ Available (law s) start p :=
  ⟨fun ⟨_,h⟩ => sound h,complete⟩

theorem same_proof {g : Ctx} {t j : Term} :
    (∃ n, Packet.fact (answer s g t j) ∈ layer s n) ↔ Derives (answer s g t j) := by
  rw [packet_iff, Pairing.fact_iff, space_iff]
  exact and_iff_right (List.prefix_refl s)

theorem coverage {g : Ctx} {j : Term} :
    (∃ n t, Packet.fact (answer s g t j) ∈ layer s n) ↔ Provable s g j := by
  rw [exists_comm]
  exact exists_congr fun _ => same_proof

theorem trace_iff {g : Ctx} {t j : Term} :
    (∃ xs, Packet.fact (answer s g t j) ∈ trace s xs) ↔ Derives (answer s g t j) := by
  rw [← same_proof]
  constructor
  · exact fun ⟨_,h⟩ => packet_iff.mpr (trace_ok h)
  · exact fun ⟨n,h⟩ => ⟨(List.range n).reverse,by rwa [prefix_eq]⟩

/-- Match the exact question only after a full observation. -/
def answers (s : Sig) (g : Ctx) (j : Term) (n : Nat) : Finset Term :=
  (layer s n).biUnion fun p =>
    match p with
    | .fact (.answer a b t c) => if (a,b,c) = (s,g,j) then {t} else ∅
    | _ => ∅

theorem answers_iff {g : Ctx} {j t : Term} :
    t ∈ answers s g j n ↔ Packet.fact (answer s g t j) ∈ layer s n := by
  constructor
  · intro h
    obtain ⟨p,hp,r⟩ := Finset.mem_biUnion.mp h
    split at r
    · split at r <;> simp_all
    · simp at r
  · intro h
    exact Finset.mem_biUnion.mpr ⟨_,h,by simp⟩

theorem readout {g : Ctx} {t j : Term} :
    (∃ n, t ∈ answers s g j n) ↔ Derives (answer s g t j) := by
  simp only [answers_iff,same_proof]

/-- The paper numbers raw steps. We number instructions. Finite layer
numbers may differ, but every individual reachable packet agrees. -/
theorem same_network :
    (∃ n, p ∈ layer s n) ↔ ∃ n, Indexed.Token.carry p ∈ ProofSpace.stage s n := by
  rw [packet_iff, ← Indexed.indexed_iff]
  exact (binary_iff _).symm

/-- Uniform compilation preserves each answer, not the discovery layer. -/
theorem compiled_readout :
    ∃ compile : Sig → Nat.Partrec.Code, Universal.LF.Compiler compile ∧
      ∀ s g j p, (∃ n, p ∈ answers s g j n) ↔
        ∃ n, Universal.Cell.clause (compile s) [] (Encodable.encode (answer s g p j)) ∈
          Universal.stage Universal.machine {compile s} n := by
  obtain ⟨c,h⟩ := Universal.LF.compiler_exists
  exact ⟨c,h,fun s g j p => readout.trans (h.witness s g p j).symm⟩

end Ipse.L2
