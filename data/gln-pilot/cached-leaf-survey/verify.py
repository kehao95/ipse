"""Replay the selected compression patches against the pinned gln baseline."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

DIRECTORY = Path(__file__).resolve().parent
sys.path.insert(0, str(DIRECTORY.parent / "lean-source"))
from verify_variants import audit_variant

BASELINE = "9924a353b78b2920c20fdf585ae0e302d6206451"


def replay(gln, lean_path):
    metrics = json.loads((DIRECTORY / "metrics.json").read_text())
    print(f"baseline={BASELINE}", flush=True)
    with tempfile.TemporaryDirectory(prefix="gln-leaf-verify-") as scratch:
        for module, item in metrics.items():
            root = Path(scratch) / module
            relative = item["path"]
            source = root / relative
            original = subprocess.check_output(["git", "-C", gln, "show", f"{BASELINE}:{relative}"])
            source.parent.mkdir(parents=True)
            source.write_bytes(original)
            subprocess.run(["git", "apply", "--whitespace=error", str(DIRECTORY / f"{module}.patch")],
                           cwd=root, check=True)
            interface = None
            for arm, content in (("original", original), (item["selected"], source.read_bytes())):
                directory = root / arm
                directory.mkdir()
                (directory / f"{module}.lean").write_bytes(content)
                # Upstream InducedCosetCombinatorics has deprecation and simp linter warnings.
                public, (lines, size), nodes = audit_variant(
                    directory, module, item["proof_group"], lean_path,
                    strict=module != "InducedCosetCombinatorics")
                if interface is None:
                    interface = public
                elif public != interface:
                    raise ValueError(f"{module}: public type or transitive axiom set changed")
                expected = item["variants"][arm]
                actual = (len(public), lines, size, nodes)
                if actual != tuple(expected[key] for key in ("declarations", "lines", "bytes", "proof_nodes")):
                    raise ValueError(f"{module} {arm}: unexpected measurements {actual}")
                print(f"{module} {arm} declarations={len(public)} lines={lines} bytes={size} nodes={nodes}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify.py GLN_CHECKOUT")
    replay(sys.argv[1], os.environ["GLN_LEAN_PATH"])
