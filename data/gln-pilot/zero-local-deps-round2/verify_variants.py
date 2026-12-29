"""Compile each full before and after module and compare its public declarations."""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).parent.resolve()
lean = ["lean", "+leanprover/lean4:v4.34.1"]
basepath = os.environ["GLN_LEAN_PATH"]
outline = {
    "Eigenspaces": ["finrank_blocks", "mem_eig_blocks"],
    "CentralExtension": ["incl", "central", "mul_pair"],
}
for module, group in outline.items():
    before = (root / "before" / f"{module}.lean").read_text()
    ns = re.search(r"(?m)^namespace ([\w.]+)$", before)[1]
    names = re.findall(r"(?m)^(?:@\[[^\n]*?\] )?(?:theorem|lemma|def) (\S+?)(?=[:\s])", before)
    scope = ", ".join(f"`{ns}.{name}" for name in names)
    seen = ", ".join(f'"{ns}.{name}"' for name in group)
    source = f"""import {module}
import Portable
open Lean Meta IpseBridge
partial def nodes : Expr → Nat
  | .app f a => 1 + nodes f + nodes a
  | .lam _ t b _ | .forallE _ t b _ => 1 + nodes t + nodes b
  | .letE _ t v b _ => 1 + nodes t + nodes v + nodes b
  | .mdata _ e | .proj _ _ e => 1 + nodes e
  | _ => 1
run_meta do
  let mut results : Array Json := #[]
  for n in [{scope}] do
    let info ← getConstInfo n
    let axioms := (← collectAxioms n).map Name.toString
    results := results.push <| Json.arr #[toJson n.toString, Portable.encode info.type,
      toJson (axioms.qsort (· < ·))]
  IO.FS.writeFile "{module}.interface.json" (Json.arr results).compress
  let mut total := 0
  for (n, decl) in (← getEnv).constants.toList do
    if !([{seen}] : List String).any (fun selected => n.toString.endsWith selected) then
      continue
    match decl with
    | .thmInfo info =>
      Portable.certify info.type info.value
      total := total + nodes info.value
    | .defnInfo info => total := total + nodes info.value
    | _ => throwError "expected a theorem or definition {{n}}"
  logInfo m!"affected_proof_nodes={{total}}"
"""
    counts = []
    stats = []
    for arm in ("before", "after"):
        cwd = root / arm
        env = {**os.environ, "LEAN_PATH": str(cwd) + ":" + basepath}
        log = subprocess.check_output([*lean, "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                                      cwd=cwd, env=env, text=True)
        if log.strip():
            print(log.strip())
        (cwd / "Audit.lean").write_text(source)
        outcome = subprocess.check_output([*lean, "Audit.lean"], cwd=cwd, env=env, text=True)
        counts.append(int(re.search(r"affected_proof_nodes=(\d+)", outcome)[1]))
        text = (cwd / f"{module}.lean").read_text()
        stats.append((len(text.splitlines()), len(text.encode())))
    first, last = [(root / arm / f"{module}.interface.json").read_bytes() for arm in ("before", "after")]
    assert first == last, f"{module}: public type or axiom set changed"
    print(f"{module}: public_declarations={len(names)} same_types_and_axioms, "
          f"lines_and_bytes={stats}, affected_proof_nodes={counts}", flush=True)
