"""Attempt the same gln statements and automatically chosen proof cuts with the Ipse Lean bridge."""
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
IPSE = Path(sys.argv[1])
GLN = Path(os.environ.get("GLN_CHECKOUT", IPSE / "data/gln")).resolve()
BASELINE = "9924a353b78b2920c20fdf585ae0e302d6206451"
LEAN = ["lean", "+leanprover/lean4:v4.34.1"]
TARGETS = {
    "PrismIdentity": ("ArtinConjecture/GaloisFields/HomologicalAlgebra/ShapiroLemma", "prism"),
    "EndomorphismLifts": ("Results/AllFields/ProperMotives", "comp"),
    "PerfectPairings": ("Results/AllFields/Kunneth", "left"),
    "AbelSummation": ("Results/Clauses/AutomorphicForms/JointSatoTate", "primitive"),
    "CartanHilbertSchmidtNorm": ("Results/Clauses/LieTheory/MaximalCompactSubgroups", "N_right"),
    "Eigenspaces": ("Results/AllFields/WeilFormLifts", "finrank_blocks"),
    "CentralExtension": ("Results/Clauses/AutomorphicForms/TwistedDescent", "central"),
    "InducedCosetCombinatorics": ("Reciprocity/RegularWeight/GaloisRepresentations/SymmetricPowerProducts", "act_inv'"),
    "IntermediateFields": ("Results/AllFields/SatoTate", "conjugate"),
    "ClassFunctionMeans": ("Results/Clauses/GaloisRepresentations/SatoTateGroups", "square"),
    "ConicRing": ("Results/AllFields/NormalCone", "clears"),
    "MultisetPairs": ("Results/AllFields/MackeyObstruction", "pairs_cons"),
}
ENV = {**os.environ, "IPSE_BIN": str(ROOT / "bin")}
LIBS = os.environ["GLN_LEAN_PATH"]


def run(args, work, log, env, timeout):
    with log.open("w") as out:
        try:
            return subprocess.run(args, cwd=work, stdout=out, stderr=subprocess.STDOUT, env=env,
                                  timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            out.write("\nEXTERNAL_TIMEOUT\n")
            return 124


def trial(module, source_dir, target):
    path = f"{source_dir}/{module}.lean"
    work = ROOT / "trials-report" / module
    work.mkdir(parents=True, exist_ok=True)
    env = {**ENV, "LEAN_PATH": f"{work}:{ROOT / 'bridge'}:{LIBS}"}
    source = subprocess.check_output(["git", "-C", GLN, "show", f"{BASELINE}:{path}"]).decode()
    (work / f"{module}.lean").write_text(source)
    ns = ".".join(re.findall(r"^namespace ([\w.]+)$", source, re.M))
    if module == "MultisetPairs":
        ns = ns.removesuffix(".Duality")
    name = f"{ns}.{target}"
    code = run([*LEAN, "-o", f"{module}.olean", f"{module}.lean"],
               work, work / "original.log", env, 45)
    if code:
        print(f"{module} ORIGINAL_FAILED {code}", flush=True)
        return
    for mode in ("plain", "hints", "cut"):
        out = work / mode
        out.mkdir(exist_ok=True)
        driver = f"import {module}\nimport Probe\n\nrun_meta GlnProbe.run `{name} \"{mode}\"\n"
        (work / "Run.lean").write_text(driver)
        log = out / "probe.log"
        code = run([*LEAN, "Run.lean"], work, log, {**env, "IPSE_OUT": str(out)}, 20)
        status = [line.removeprefix("Run.lean:4:0: ") for line in log.read_text().splitlines()
                  if re.search(r"FULL_|CUT_|^EXTERNAL_TIMEOUT", line)]
        print(module, mode, code, status or log.read_text().splitlines()[-2:], flush=True)


if __name__ == "__main__":
    for module in sys.argv[2:] or TARGETS:
        trial(module, *TARGETS[module])
