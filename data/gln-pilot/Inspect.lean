import Continuity
import Portable
open Lean Meta IpseBridge

set_option pp.universes true

run_meta do
  for name in [`MainClauses.ArithmeticGeometry.AllSums.Cover.continuous_conj,
               `MainClauses.ArithmeticGeometry.AllSums.Cover.continuous_scalar] do
    let .thmInfo info ← getConstInfo name | throwError "No theorem {name}"
    logInfo m!"{name}: universe parameters {info.levelParams}"
    unless info.levelParams.isEmpty do
      logInfo m!"Instantiate universes before using monomorphic Portable."
    let zeros := info.levelParams.map fun _ => Level.zero
    let type := info.type.instantiateLevelParams info.levelParams zeros
    let value := info.value.instantiateLevelParams info.levelParams zeros
    Portable.certify type value
    let body ← ppExpr value
    logInfo m!"Portable accepted {name}. Kernel term: {body}"
    let record := Json.arr #[Portable.encode type, Portable.encode value]
    IO.FS.writeFile (name.toString.splitOn "." |>.getLast! |>.append ".json") record.compress
