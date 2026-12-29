"""Compile each full before and after module and compare its public declarations."""
import json
from pathlib import Path
import os
import re
import subprocess

LEAN = ["lean", "+leanprover/lean4:v4.34.1"]
OUTLINE = {
    "EndomorphismLifts": ["comp", "base", "trans", "lift_postcompose"],
    "PerfectPairings": ["left", "right", "baseChange_flip"],
    "PrismIdentity": ["hP_one", "homotopy_zero", "hP_rec", "dH_eq_tail_sub_dH_cons", "alternatingSum_succ", "dH_cons", "prism"],
}


def audit_variant(cwd, module, group, lean_path, strict=True):
    """Compile and audit a complete source variant in its own directory."""
    cwd = cwd.resolve()
    source_path = Path(*module.split(".")).with_suffix(".lean")
    seen = ", ".join(f'"{name}"' for name in group)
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
  let env ← getEnv
  let some mod := env.getModuleIdx? `{module} | throwError "cannot locate audited module"
  let mut entries : Array (String × Json) := #[]
  let mut total := 0
  for (n, decl) in env.constants.toList do
    if env.getModuleIdxFor? n != some mod then continue
    if !n.isInternalDetail && !isPrivateName n then
      let axioms := (← collectAxioms n).map Name.toString
      entries := entries.push (n.toString, Json.arr #[toJson n.toString, Portable.encode decl.type,
        toJson (axioms.qsort (· < ·))])
    if !([{seen}] : List String).any (fun selected => n.toString.endsWith ("." ++ selected)) then
      continue
    let .thmInfo info := decl | continue
    Portable.certify info.type info.value
    total := total + nodes info.value
  let results := (entries.qsort (fun a b => a.1 < b.1)).map Prod.snd
  if results.isEmpty then throwError "empty public interface"
  IO.FS.writeFile "{module}.interface.json" (Json.arr results).compress
  logInfo m!"affected_proof_nodes={{total}}"
"""
    env = {**os.environ, "LEAN_PATH": str(cwd) + ":" + lean_path}
    compile_args = [*LEAN]
    if strict:
        compile_args += ["-DwarningAsError=true"]
    compiled = subprocess.run([*compile_args, "-o", str(source_path.with_suffix(".olean")), str(source_path)],
                              cwd=cwd, env=env, text=True, capture_output=True, timeout=90)
    (cwd / "compile.log").write_text(compiled.stdout + compiled.stderr)
    compiled.check_returncode()
    if compiled.stdout.strip():
        print(compiled.stdout.strip())
    (cwd / "Audit.lean").write_text(source)
    audited = subprocess.run([*LEAN, "-DwarningAsError=true", "Audit.lean"],
                             cwd=cwd, env=env, text=True, capture_output=True, timeout=90)
    (cwd / "audit.log").write_text(audited.stdout + audited.stderr)
    audited.check_returncode()
    interface = json.loads((cwd / f"{module}.interface.json").read_bytes())
    text = (cwd / source_path).read_bytes()
    nodes = int(re.search(r"affected_proof_nodes=(\d+)", audited.stdout)[1])
    return interface, (len(text.splitlines()), len(text)), nodes


def main():
    root = Path(__file__).parent.resolve()
    for module, group in OUTLINE.items():
        before, after = (audit_variant(root / arm, module, group, os.environ["GLN_LEAN_PATH"],
                                       strict=module != "PrismIdentity") for arm in ("before", "after"))
        assert before[0] == after[0], f"{module}: public type or axiom set changed"
        print(f"{module}: public_declarations={len(before[0])} same_types_and_axioms, "
              f"lines_and_bytes={[before[1], after[1]]}, affected_proof_nodes={[before[2], after[2]]}", flush=True)


if __name__ == "__main__":
    main()
