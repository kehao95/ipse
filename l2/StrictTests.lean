import Grammar
import Queue

/-! Examples of finite positive and negative *observations*. No example
extends the law, and no finite miss is an impossibility result. -/
open Ipse Ipse.Calculus Ipse.Calculus.Term Ipse.Calculus.Judgment
open Ipse.ProofSpace Ipse.Generation.Pairing
namespace Ipse.L2.Tests

private def play (s : Sig) (cs : List Instruction) : Finset Material :=
  L2.trace s (cs.reverse.map Encodable.encode)

-- Direct observations of the unmodified infinite stream.
#guard layer [] 0 = initial
#guard initial ⊆ layer [] 16
#guard Packet.fact (context [] []) ∈ layer [] (Encodable.encode (Instruction.root []) + 2)

-- Give a few rule addresses out of order. All pairs in the resulting
-- network still meet. No term, even a candidate for submit, is a fact.
private def fragment : List Instruction :=
  [.root [], .universeRule [] [], .declare [] type kind, .root atom,
   .constantRule atom [] 0 ⟨type,none⟩, .bind atom [] A, .variableRule atom [A] 0 A,
   .constantRule atom [A] 0 ⟨type,none⟩, .form atom [] A A type,
   .intro atom [] A A type (var 0), .submit atom [] (pi A A) (lam A (var 0)),
   .submit atom [] (pi A A) (var 0), .submit atom [] A (var 0),
   .delta atom 0 type A]

private def sample := play atom (fragment ++ List.replicate 12 (.root []))
#guard Packet.fact (answer atom [] (lam A (var 0)) (pi A A)) ∈ sample
#guard Packet.fact (answer atom [] (var 0) (pi A A)) ∉ sample
#guard Packet.fact (answer atom [] (var 0) A) ∉ sample
#guard Packet.fact (equal atom (con 0) A) ∉ sample
#guard Packet.fact (valid atom) ∉ play [] (fragment ++ List.replicate 12 (.root []))
#guard Packet.fact (answer atom [] (lam A (var 0)) (pi A A)) ∉
  play atom [.submit atom [] (pi A A) (lam A (var 0)),.root [],.root []]

-- Repeated use of a fact consumes one position at a time.
private def x := equal [] type type
private def edge : Edge := ⟨(),[x,x],x⟩
#guard join (.need edge x [x]) (.fact x) = {.need edge x []}
#guard join (.need edge x []) (.fact x) = {.fact x}
#guard join (.fact x) (.need edge x []) = ∅
#guard join (.need edge x []) (.fact (equal atom type type)) = ∅
-- A real FIFO run can launch and discharge a rule, even with gaps in
-- the stream of valid addresses. A fact can fill the same need twice.
private def fifo : Fifo.Queue :=
  ⟨[], [.fact x,.need edge x [x]]⟩
#guard (Fifo.tick (Fifo.tick fifo []) []).pending = [.need edge x []]
#guard .fact x ∈ (Fifo.tick (Fifo.tick (Fifo.tick fifo []) []) []).pending
#guard Packet.fact (context [] []) ∈
  (Fifo.run [] (Encodable.encode (Instruction.root []) + 8)).seen
#print axioms Ipse.L2.Fifo.processed
#print axioms Ipse.L2.Fifo.same_network
#print axioms Ipse.L2.Fifo.readout

-- The universal code preserves the same evidence and does not borrow
-- declarations or discharge a temporary assumption in the empty scope.
#print axioms Ipse.L2.compiled_steps
#print axioms Ipse.L2.compiled_readout
#print axioms Ipse.Universal.LF.Compiler.conditionals
#print axioms Ipse.Universal.LF.Compiler.no_import
#print axioms Ipse.Universal.LF.Compiler.no_escape
#print axioms Ipse.L2.packet_iff
#print axioms Ipse.L2.same_network
#print axioms Ipse.L2.trace_iff
#print axioms Ipse.L2.readout
#print axioms Ipse.L2.coverage
#print axioms Ipse.L2.grammar_iff

end Ipse.L2.Tests
