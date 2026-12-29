import Compilation

/-! From equality of the raw books to equality of the consequences.
    The readout names the original proof term, not just the truth value.
    Neither direction requires a bound on the depth of the search. -/
namespace Ipse.Universal.LF
open Calculus Judgment Generation Cell Encodable Nat.Partrec

/-- Even the reverse inclusion holds on arbitrary natural numbers:
    unrecognised codes cannot become facts. -/
theorem wire_closure (R : Law Judgment Unit) (S : Set Judgment) :
    closure (wire '' R) (encode '' S) = encode '' closure R S := by
  apply Set.Subset.antisymm
  · refine least (Set.image_mono seed) ?_
    rintro _ ⟨e,he,rfl⟩ en
    refine ⟨e.output, closed R S e he ?_,rfl⟩
    intro a ha
    obtain ⟨b,hb,eq⟩ := en (encode a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact encode_injective eq ▸ hb
  · rintro _ ⟨x,hx,rfl⟩
    refine least (R := R) (S := S) (D := {a | encode a ∈ closure (wire '' R) (encode '' S)})
      (fun a ha => seed ⟨a,ha,rfl⟩) ?_ hx
    intro e he en
    apply closed (wire '' R) (encode '' S) (wire e) ⟨e,he,rfl⟩
    intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact en b hb

variable {compile : Sig → Code}

namespace Compiler

private theorem preimage_iff {A B : Type} {f : A → B} (h : Function.Injective f)
    {x : A} {S : Set A} : f x ∈ f '' S ↔ x ∈ S :=
  ⟨fun ⟨_,ha,eq⟩ => h eq ▸ ha,fun hx => ⟨_,hx,rfl⟩⟩

theorem raw_steps (h : Compiler compile) (s : Sig) :
    rules machine (compile s) = wire '' rules offers s := presented (h.exactRules s)

theorem step_iff (h : Compiler compile) (s : Sig) (e : Instance) :
    wire e ∈ rules machine (compile s) ↔ e ∈ rules offers s := by
  rw [h.raw_steps]
  exact preimage_iff wire_injective

theorem consequences (h : Compiler compile) (s : Sig) (S : Set Judgment) :
    closure (rules machine (compile s)) (encode '' S) =
      encode '' closure (rules offers s) S := by
  rw [h.raw_steps,wire_closure]

theorem facts (h : Compiler compile) (s : Sig) :
    closure (rules machine (compile s)) ∅ = encode '' ProofSpace.Space s := by
  simpa only [Set.image_empty,restore] using h.consequences s ∅

/-- The original direct readout and the universal interpreter agree
    pointwise, even with other theories present. -/
theorem direct_iff (h : Compiler compile) (B : Set Sig) (s : Sig) (q : Judgment) :
    (∃ n, clause (compile s) [] (encode q) ∈ stage machine (compile '' B) n) ↔
    (∃ n, clause s [] q ∈ stage offers B n) := by
  rw [exact_space,exact_space,h.facts,restore,
    preimage_iff h.separate,preimage_iff encode_injective]

theorem conditionals (h : Compiler compile) (B : Set Sig) (s : Sig)
    (A : List Judgment) (q : Judgment) :
    (∃ n, clause (compile s) [] (A.map encode,encode q) ∈
      stage (Conditional.extend machine) (compile '' B) n) ↔
    (∃ n, clause s [] (A,q) ∈ stage (Conditional.extend offers) B n) := by
  have eq : Conditional.stock (A.map encode) = encode '' Conditional.stock A := by
    ext a
    exact List.mem_map
  rw [exact_space,exact_space,Conditional.conditional_iff,Conditional.conditional_iff,
    eq,h.consequences,preimage_iff h.separate,
    preimage_iff encode_injective]

/-- Uniformly in other theories, with every conditional result available. -/
theorem answers (h : Compiler compile) (B : Set Sig) (s : Sig) (g : Ctx) (p j : Term) :
    (∃ n, clause (compile s) [] ([],encode (answer s g p j)) ∈
      stage (Conditional.extend machine) (compile '' B) n) ↔
    s ∈ B ∧ Derives (answer s g p j) :=
  (h.conditionals B s [] _).trans (with_lemmas B s g p j)

theorem witness (h : Compiler compile) (s : Sig) (g : Ctx) (p j : Term) :
    (∃ n, clause (compile s) [] (encode (answer s g p j)) ∈
      stage machine {compile s} n) ↔ Derives (answer s g p j) := by
  simpa using (h.direct_iff {s} s _).trans (together {s} s g p j)

theorem target (h : Compiler compile) (s : Sig) (g : Ctx) (j : Term) :
    Provable s g j ↔ ∃ n p, clause (compile s) [] (encode (answer s g p j)) ∈
      stage machine {compile s} n := by
  rw [exists_comm]
  exact exists_congr fun p => (h.witness s g p j).symm

/-- A second seed may validate its own extra declaration. It cannot
    license even that same declaration under the smaller signature. -/
theorem no_import (h : Compiler compile) (s : Sig) (d : Decl) :
    ¬ ∃ n, clause (compile s) [] (encode (valid (s ++ [d]))) ∈
      stage machine (compile '' {s,s ++ [d]}) n := by
  rw [h.direct_iff,exact_space,restore]
  exact fun x => ProofSpace.no_new_assumption s d x.2

theorem no_escape (h : Compiler compile) (s : Sig) (j : Term) (i : ℕ) :
    ¬ ∃ n, clause (compile s) [] (encode (answer s [] (.var i) j)) ∈
      stage machine {compile s} n := by
  rw [h.witness]
  exact fun d => ProofSpace.no_escape i (ProofSpace.evidence_iff.mp d)

private def reported : Cell Code ℕ → Term
  | .clause _ [] k => match decode k with
    | some (answer _ _ _ j) => j
    | _ => .type
  | _ => .type

/-- At each depth some provable target is still missing, for every witness. -/
theorem no_uniform_depth (h : Compiler compile) (n : ℕ) :
    ∃ j, (∃ m p, clause (compile ProofSpace.atom) []
                (encode (answer ProofSpace.atom [] p j)) ∈
                stage machine {compile ProofSpace.atom} m) ∧
      ∀ p, clause (compile ProofSpace.atom) [] (encode (answer ProofSpace.atom [] p j)) ∉
        stage machine {compile ProofSpace.atom} n := by
  have fin := finite (E := machine) (Set.finite_singleton (compile ProofSpace.atom)) n
  obtain ⟨j,ok,miss⟩ := ProofSpace.finite_misses (fin.image reported)
  exact ⟨j,(h.target _ _ _).mp ok,fun _ mem => miss ⟨_,mem,by simp [reported,encodek]⟩⟩

end Compiler

/-- Quantifiers in order: choose one primitive recursive compiler, then
    any signature, context and target. Only the signature determines the seed. -/
theorem l2 :
    ∃ compile : Sig → Code, Compiler compile ∧
      ∀ s g j, Provable s g j ↔ ∃ n p,
        clause (compile s) [] (encode (answer s g p j)) ∈ stage machine {compile s} n := by
  obtain ⟨c,h⟩ := compiler_exists
  exact ⟨c,h,h.target⟩

end Ipse.Universal.LF
