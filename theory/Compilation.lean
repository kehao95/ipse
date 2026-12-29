import RuleCode

/-! One uniform compiler, specialised only to the mother signature. Its
    output is code for recognising *one proposed step*. Negative inputs
    need not halt. The universal network never waits on such an input. -/
namespace Ipse.Universal.LF
open Calculus Judgment Generation Nat.Partrec Encodable Primrec

/-- Preserve the entire ordered premise list, including repeated uses. -/
def wire (e : Instance) : Step ℕ Unit := ⟨(),e.inputs.map encode,encode e.output⟩

theorem wire_injective : Function.Injective wire := by
  rintro ⟨⟨⟩,xs,x⟩ ⟨⟨⟩,ys,y⟩ h
  simp only [wire,Step.mk.injEq,true_and] at h
  rw [List.map_injective_iff.mpr encode_injective h.1,encode_injective h.2]

theorem pr_wire : Primrec wire := by
  have xs : Primrec (fun e : Instance => e.inputs.map encode) :=
    list_map (fst.comp (snd.comp pr_fields)) (Primrec.encode.comp₂ .right)
  have y := Primrec.encode.comp (snd.comp (snd.comp pr_fields))
  exact encode_iff.mp ((Primrec.encode (α := Unit × List ℕ × ℕ)).comp
    ((const ()).pair (xs.pair y)))

/-- The first component is the signature, the second the question
    "is this raw step authorised?". The index names only a proposal. -/
def accepts (input i : ℕ) : Bool :=
  let e := (decode input.unpair.1).bind (fun s => offers s i)
  decide (e.map (fun a => encode (wire a)) = some input.unpair.2)

theorem pr_accepts : Primrec₂ accepts := by
  have h : Primrec fun p : ℕ × ℕ =>
      (decode p.1.unpair.1).bind (fun s => offers s p.2) :=
    option_bind (Primrec.decode.comp (fst.comp (unpair.comp fst)))
      (to₂ (pr_offers.comp snd (snd.comp fst)))
  exact to₂ ((Primrec.eq.comp
    ((option_map₁ (Primrec.encode.comp pr_wire)).comp h)
    (option_some.comp (snd.comp (unpair.comp fst)))).decide)

theorem accepts_iff (s : Sig) (e : Step ℕ Unit) :
    (∃ i, accepts (Nat.pair (encode s) (encode e)) i = true) ↔
      e ∈ wire '' rules offers s := by
  simp only [accepts,Nat.unpair_pair,encodek,Option.bind_some,decide_eq_true_eq,
    Option.map_eq_some_iff,encode_injective.eq_iff]
  constructor
  · rintro ⟨i,a,ha,rfl⟩
    exact ⟨a,⟨i,ha⟩,rfl⟩
  · rintro ⟨a,⟨i,ha⟩,rfl⟩
    exact ⟨i,a,ha,rfl⟩

def recogniser (input : ℕ) : Part ℕ :=
  Nat.rfind (fun i => Part.some (accepts input i))

theorem recognises (s : Sig) (e : Step ℕ Unit) :
    (recogniser (Nat.pair (encode s) (encode e))).Dom ↔
      e ∈ wire '' rules offers s := by
  rw [← accepts_iff,recogniser]
  refine Nat.rfind_dom.trans ?_
  exact exists_congr fun i =>
    ⟨fun h => (Part.mem_some_iff.mp h.1).symm,
     fun h => ⟨Part.mem_some_iff.mpr h.symm,fun _ => trivial⟩⟩

theorem recogniser_partrec : Nat.Partrec recogniser :=
  Partrec.nat_iff.mp (Partrec.rfind pr_accepts.to_comp.partrec₂)

/-- A single code works for every signature. No oracle for proof search. -/
structure Compiler (compile : Sig → Code) : Prop where
  computable : Primrec compile
  separate : Function.Injective compile
  exactRules : ∀ s, Presents (compile s) (wire '' rules offers s)

theorem compiler_exists : ∃ compile, Compiler compile := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp recogniser_partrec
  refine ⟨fun s => c.curry (encode s), Code.primrec₂_curry.comp (const c) Primrec.encode,
    ?_,?_⟩
  · intro s t h
    simp only [Code.curry,Code.comp.injEq, Code.pair.injEq,true_and,and_true] at h
    exact encode_injective (Code.const_inj h)
  · intro s e
    rw [Code.eval_curry,hc,recognises]

end Ipse.Universal.LF
