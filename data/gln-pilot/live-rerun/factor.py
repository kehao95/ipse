"""Run the existing portable term-sharing pass with four substitutions per theorem."""
from run import ENV, LEAN, LIBS, ROOT, TARGETS, run
import re


def main():
    for module, (_, target) in TARGETS.items():
        work = ROOT / "trials-report" / module
        if not (work / f"{module}.olean").exists():
            print(module, "NO_OLEAN", flush=True)
            continue
        src = (work / f"{module}.lean").read_text()
        ns = ".".join(re.findall(r"^namespace ([\w.]+)$", src, re.M))
        if module == "MultisetPairs":
            ns = ns.removesuffix(".Duality")
        name = f"{ns}.{target}"
        (work / "Factor.lean").write_text(f"import {module}\nimport Share\nrun_meta SingleProof.measure `{name}\n")
        env = {**ENV, "LEAN_PATH": f"{work}:{ROOT / 'bridge'}:{LIBS}"}
        log = work / "factor.log"
        code = run([*LEAN, "Factor.lean"], work, log, env, 25)
        status = [line for line in log.read_text().splitlines() if "FACTOR " in line]
        print(module, code, status or log.read_text().splitlines()[-3:], flush=True)


if __name__ == "__main__":
    main()
