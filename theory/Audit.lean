import Growth
import Local
import Fair
import Binding
import Series
import Residual
import Choices
import Observation
import Split
import Relaxation
import Withdrawal
import Generalize
import GenerationExamples
import ClosureCode
import Lean

/-! Check every local declaration, including private helpers, after elaboration.
    The three ordinary Lean axioms are the entire allow-list. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let files ← System.FilePath.readDir "."
  for path in files do
    if path.path.extension != some "lean" || path.fileName == "Audit.lean" then continue
    let m := (path.path.fileStem.getD "").toName
    let some idx := env.getModuleIdx? m | throwError "module {m} was not checked"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "empty module {m}"
    for c in names do
      for ax in ← collectAxioms c do
        unless allowed.contains ax do throwError "{c} uses {ax}"
    total := total + 1
  if total == 0 then throwError "run this file inside the theory directory"
  logInfo m!"Checked {total} modules. Allowed axioms: {allowed}"
