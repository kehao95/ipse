"""Compile a finite family of source rewrites of finrank_blocks."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import csv
import itertools
import json
from pathlib import Path
import re
import subprocess
import time

LEAN = ["lean", "+leanprover/lean4:v4.34.1"]
AUDIT = """
open Lean Meta
partial def measuredNodes : Expr → Nat
  | .app f a => 1 + measuredNodes f + measuredNodes a
  | .lam _ t b _ | .forallE _ t b _ => 1 + measuredNodes t + measuredNodes b
  | .letE _ t v b _ => 1 + measuredNodes t + measuredNodes v + measuredNodes b
  | .mdata _ e | .proj _ _ e => 1 + measuredNodes e
  | _ => 1
run_meta do
  let root := `SectionsAndComplements.Close.Gr.Lin.finrank_blocks
  let .thmInfo info ← getConstInfo root | throwError "missing target"
  let mut count := measuredNodes info.value
  let mut bytes := (Json.arr #[IpseBridge.Portable.encode info.type,
    IpseBridge.Portable.encode info.value]).compress.utf8ByteSize
  let axioms := (← collectAxioms root).map Name.toString |>.qsort (· < ·)
  for (name, decl) in (← getEnv).constants.toList do
    if !name.toString.endsWith ".Lin.mem_eig_blocks" then continue
    let .thmInfo helper := decl | throwError "unexpected helper"
    count := count + measuredNodes helper.value
    bytes := bytes + (Json.arr #[IpseBridge.Portable.encode helper.type,
      IpseBridge.Portable.encode helper.value]).compress.utf8ByteSize
  let report := Json.mkObj [("nodes", toJson count), ("proof_bytes", toJson bytes),
    ("axioms", toJson axioms), ("type", IpseBridge.Portable.encode info.type)]
  IO.FS.writeFile "metrics.json" (report.compress ++ "\\n")
"""
SIMP = "  simp only [mem_eig, funext_iff, Sigma.forall, block_mulVec, Pi.smul_apply]\n"
HELPERS = {
    "pointwise": SIMP + "  exact ⟨fun h i g a => h g i a, fun h g i a => h i g a⟩\n",
    "forall-comm": SIMP + "  exact forall_comm\n",
    "rw-forall-comm": SIMP + "  rw [forall_comm]\n",
    "coordinate": """  simp only [mem_eig]
  refine ⟨fun h i g => funext fun a => ?_, fun h g => funext fun ⟨i, a⟩ => ?_⟩
  · rw [← block_mulVec]
    exact congrFun (h g) ⟨i, a⟩
  · rw [block_mulVec]
    exact congrFun (h i g) a
""",
    "simp-forall-comm": "  simp only [mem_eig, funext_iff, Sigma.forall, block_mulVec, Pi.smul_apply, forall_comm (α := G)]\n",
    "coordinate-calc": """  simp only [mem_eig]
  constructor
  · intro h i g
    funext a
    simpa only [block_mulVec, Pi.smul_apply] using congrFun (h g) ⟨i, a⟩
  · intro h g
    funext p
    obtain ⟨i, a⟩ := p
    simpa only [block_mulVec, Pi.smul_apply] using congrFun (h i g) a
""",
}
EQUIVS = {
    "bundled": """  rw [← Module.finrank_pi_fintype]
  exact LinearEquiv.finrank_eq
    { toFun v i := ⟨fun b => v.1 ⟨i, b⟩, (mem_eig_blocks M v.1).1 v.2 i⟩
      invFun w := ⟨fun p => (w p.1).1 p.2, (mem_eig_blocks M _).2 fun i => (w i).2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
""",
    "curry-inline": """  rw [← Module.finrank_pi_fintype]
  exact LinearEquiv.finrank_eq
    { __ := ((Equiv.piCurry (fun i (_ : Fin (d i)) => ℂ)).subtypeEquiv
        (mem_eig_blocks M)).trans Equiv.subtypePiEquivPi
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
""",
    "curry-named": """  rw [← Module.finrank_pi_fintype]
  let blocks := (Equiv.piCurry (fun i (_ : Fin (d i)) => ℂ)).subtypeEquiv (mem_eig_blocks M)
  exact LinearEquiv.finrank_eq
    { __ := blocks.trans Equiv.subtypePiEquivPi
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
""",
    "curry-field-first": """  rw [← Module.finrank_pi_fintype]
  exact LinearEquiv.finrank_eq
    { toEquiv := ((Equiv.piCurry (fun i (_ : Fin (d i)) => ℂ)).subtypeEquiv
        (mem_eig_blocks M)).trans Equiv.subtypePiEquivPi
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
""",
}

EXTENDED_EQUIVS = {
    "named-predicates": """  rw [← Module.finrank_pi_fintype]
  let blocks := (Equiv.piCurry (fun i (_ : Fin (d i)) => ℂ)).subtypeEquiv
    (q := fun w => ∀ i, w i ∈ eig (M i) ν) (mem_eig_blocks M)
  exact LinearEquiv.finrank_eq
    { __ := blocks.trans Equiv.subtypePiEquivPi
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
""",
    "named-linear-equivalence": """  rw [← Module.finrank_pi_fintype]
  let blocks : eig (fun g => blockDiagonal' fun i => M i g) ν ≃ₗ[ℂ]
      (∀ i, eig (M i) ν) :=
    { __ := ((Equiv.piCurry (fun i (_ : Fin (d i)) => ℂ)).subtypeEquiv
        (mem_eig_blocks M)).trans Equiv.subtypePiEquivPi
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact blocks.finrank_eq
""",
    "eta-curry": """  rw [← Module.finrank_pi_fintype]
  exact LinearEquiv.finrank_eq
    { __ := (((Equiv.piCurry fun i (_ : Fin (d i)) => ℂ).subtypeEquiv
        fun v => mem_eig_blocks M v)).trans Equiv.subtypePiEquivPi
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
""",
}
EXTENDED_HELPERS = {
    **{name: HELPERS[name] for name in ("forall-comm", "coordinate-calc")},
    "coordinate-explicit": """  simp only [mem_eig]
  refine ⟨fun h i g => funext fun a => ?_, fun h g => funext fun ⟨i, a⟩ => ?_⟩
  · rw [← block_mulVec (fun i => M i g) v i a]
    exact congrFun (h g) ⟨i, a⟩
  · rw [block_mulVec (fun i => M i g) v i a]
    exact congrFun (h i g) a
""",
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--budget", type=int, default=24)
    parser.add_argument("--family", choices=["initial", "extended"], default="initial")
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=25)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    reference = args.reference.read_text()
    pattern = r"(?ms)^(private theorem mem_eig_blocks .*? := by\n).*?(^theorem finrank_blocks .*? := by\n).*?(?=^theorem eig_smul)"
    equivs, helpers = (EQUIVS, HELPERS) if args.family == 'initial' else (
        {"curry-inline": EQUIVS["curry-inline"], **EXTENDED_EQUIVS}, EXTENDED_HELPERS)
    recipes = list(itertools.product(equivs, helpers))
    # Interleave alternatives so short prefixes sample different classes.
    recipes.sort(key=lambda pair: (
        list(equivs).index(pair[0]) + list(helpers).index(pair[1]),
        -list(helpers).index(pair[1]),
    ))
    def candidate(eq, proof):
        src, found = re.subn(pattern,
            lambda m: m[1] + helpers[proof] + "\n" + m[2] + equivs[eq] + "\n", reference)
        assert found == 1
        return src
    def measure(entry):
        rank, eq, proof, text = entry
        folder = args.out / f"{rank:03d}-{eq}-{proof}"
        folder.mkdir()
        (folder / "Eigenspaces.lean").write_text(text)
        (folder / "WithMetrics.lean").write_text("import Portable\n" + text + AUDIT)
        start = time.monotonic()
        try:
            result = subprocess.run([*LEAN, "-DwarningAsError=true", "WithMetrics.lean"],
                check=False, capture_output=True, text=True, cwd=folder, timeout=args.timeout)
            note = result.stdout + result.stderr
            status = "checked" if result.returncode == 0 else "rejected"
        except subprocess.TimeoutExpired:
            status, note = "timeout", "single candidate timed out"
        (folder / "lean.log").write_text(note)
        row = dict(rank=rank, packaging=eq, proof=proof, status=status, source_lines=len(text.splitlines()),
                   source_bytes=len(text.encode()), elapsed_ms=round((time.monotonic()-start)*1000))
        if status == "checked":
            row.update(json.loads((folder / "metrics.json").read_text()))
        return row
    baseline = measure((0, "upstream", "original", args.upstream.read_text()))
    assert baseline["status"] == "checked", baseline
    work = [(i, eq, proof, candidate(eq, proof)) for i, (eq, proof) in enumerate(recipes[:args.budget], 1)]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = list(pool.map(measure, work))
    for record in results:
        if record["status"] == "checked" and (record["type"],record["axioms"]) != (baseline["type"],baseline["axioms"]):
            record["status"] = "changed-interface"
    (args.out / "records.json").write_text(json.dumps([baseline, *results], ensure_ascii=False, indent=2))
    fields = "rank packaging proof status source_lines source_bytes nodes proof_bytes elapsed_ms".split()
    with (args.out / "sweep.tsv").open("w") as file:
        writer = csv.DictWriter(file, fields, extrasaction="ignore", delimiter="\t", lineterminator="\n", restval="-")
        writer.writeheader()
        writer.writerows([baseline, *results])
    print((args.out / "sweep.tsv").read_text(),end="")

if __name__ == "__main__":
    main()
