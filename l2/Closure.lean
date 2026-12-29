import ClosureCode

namespace Ipse.L2
open Calculus Generation Generation.Pairing ProofSpace
deriving instance DecidableEq for Judgment, Step, Packet

def instanceAt (s : Sig) (n : Nat) : Option Edge := do
  let c ← Encodable.decode (α := Instruction) n
  let e ← emit c
  if e.val.output.signature <+: s then some e.val else none

theorem index_iff (s : Sig) (e : Edge) :
    (∃ n, instanceAt s n = some e) ↔ e ∈ law s := by
  constructor
  · rintro ⟨i,h⟩
    unfold instanceAt at h
    cases hd : Encodable.decode (α := Instruction) i with
    | none => simp [hd] at h
    | some c =>
      cases ht : emit c with
      | none => simp [hd,ht] at h
      | some x =>
        by_cases p : x.val.output.signature <+: s
        · simp [hd,ht,p] at h
          exact h ▸ (show x.val ∈ law s from ⟨p,x.property⟩)
        · simp [hd,ht,p] at h
  · rintro ⟨hp,hr⟩
    obtain ⟨c,h⟩ := every_instance e hr
    cases he : emit c with
    | none => simp [he] at h
    | some x =>
      simp [he] at h
      subst e
      exact ⟨Encodable.encode c,by simp [instanceAt, he, hp]⟩

/-- The direct enumeration and the compiler share the same syntax.
    Only slot zero is reserved for the initial empty signature. -/
theorem offer_succ (s : Sig) (n : Nat) :
    Universal.LF.offers s (n+1) = instanceAt s n := by
  simp only [Universal.LF.offers,instanceAt,Universal.LF.raw,Option.bind_eq_bind,
    Option.bind_map, Function.comp_def]

/-- The empty signature is a seed in the direct layers and a
    zero-premise rule in the program. No other instruction is gained. -/
theorem compiled_steps {compile : Sig → Nat.Partrec.Code}
    (h : Universal.LF.Compiler compile) (s : Sig) (e : Edge) :
    Universal.LF.wire e ∈ Universal.rules Universal.machine (compile s) ↔
      e = ⟨(),[],.valid []⟩ ∨ ∃ i, instanceAt s i = some e := by
  rw [h.step_iff, Universal.LF.book, index_iff]

end Ipse.L2
