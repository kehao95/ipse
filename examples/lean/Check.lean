import Query
import Delivered
import Ledger
open Lean Meta HorosBridge

run_meta do
  let orig ← getConstInfo ``Horos.Discovery.shortcut
  let .thmInfo output ← getConstInfo ``recovered | throwError "missing exported theorem"
  unless ← isDefEq output.type orig.type do throwError "target changed"
  Portable.certify orig.type output.value
  unless (← collectAxioms output.name).isEmpty do throwError "expected an axiom-free proof"
  logInfo "Export verified against the original Lean goal."
