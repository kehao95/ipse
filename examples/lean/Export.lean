import Query
import Ledger
open Lean Meta HorosBridge
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.deepTerms true

-- Printing is only a proposal. The next process checks the generated file.
run_meta do
  let roots ← readHistory "parts/network.horos" "" "roots"
  let some h := roots.back? | throwError "missing export"
  let .thmInfo orig ← getConstInfo ``Horos.Discovery.shortcut | throwError "missing question"
  unless ← isDefEq orig.type h.ty do throwError "target changed"
  Portable.certify orig.type h.proof
  let ty := (← ppExpr orig.type).pretty
  let proof ← Meta.transform h.proof (post := fun e => return .done e.consumeMData.headBeta)
  let term := (← ppExpr proof).pretty
  IO.FS.writeFile "Delivered.lean" s!"import Basis\n\ntheorem recovered : {ty} :=\n  {term}\n\n#print axioms recovered\n"
