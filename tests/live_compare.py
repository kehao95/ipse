"""Sealed pairs. All policies start cold, with identical declarations and no hints."""
import hashlib
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

bin_dir = Path(sys.argv[1]).resolve()
data = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).parent / "live_holdout"
manifest = (data / "SHA256SUMS").read_bytes()
if hashlib.sha256(manifest).hexdigest() != "45c62914219273771c55be4630069f9cfb41456a4f4c992107b65644cea70614":
    raise ValueError("not the frozen manifest")
files = {}
for line in manifest.decode().splitlines():
    digest, path = line.split()
    if hashlib.sha256((data / path).read_bytes()).hexdigest() != digest:
        raise ValueError("changed fixture " + path)
    files[path] = data / path


def invoke(tool, *args, pending=False):
    p = subprocess.run([bin_dir / tool, *args], capture_output=True, text=True, timeout=60)
    if p.returncode not in ((0, 2) if pending else (0,)):
        raise RuntimeError((p.args, p.returncode, p.stderr))
    if p.returncode and not p.stderr.startswith("unresolved"):
        raise RuntimeError(p.stderr)
    return p


def trial(pair, policy, tmp):
    start = time.monotonic()
    src = files[pair + "/source.q"]
    dst = files[pair + "/target.q"]
    db, proof, bundle = (tmp / x for x in ("trial.ipse", "answer", "bundle"))
    if policy == "prove":
        # Separate reference engine. Its step counter uses different units.
        result = invoke("prove", dst, proof, pending=True)
        issued = int(re.search(r"steps=(\d+)", result.stderr + result.stdout)[1])
    else:
        invoke("ipse-live", "add", db, "src", src)
        invoke("ipse-live", "add", db, "dst", dst)
        if policy != "scratch":
            invoke("ipse-live", "link", db, "src", "dst", policy)
        run = invoke("ipse-live", "run", db, "--workers", "1", "--steps", "128", "--until", "dst")
        issued = int(re.search(r"issued=(\d+)", run.stdout)[1])
        result = invoke("ipse-live", "proof", db, "dst", dst, proof, pending=True)
    if result.returncode == 0:
        invoke("ipse", "check", dst, proof, "--save", bundle)
        invoke("ipse", "replay", dst, bundle)
    return result.returncode == 0, issued, time.monotonic() - start


pairs = [f"{i:02d}" for i in range(1, 9)]
outcomes = {}
for policy in ("scratch", "instances", "after-root", "live", "prove"):
    solved, steps, elapsed = set(), [], 0.0
    for pair in pairs:
        with tempfile.TemporaryDirectory(prefix="ipse-pair-") as root:
            ok, cost, dt = trial(pair, policy, Path(root))
        if ok:
            solved.add(pair)
        steps.append(cost)
        elapsed += dt
    outcomes[policy] = solved
    print(policy, "solved", sorted(solved), "steps", steps, "total_s", round(elapsed, 3))
for control in ("scratch", "instances", "after-root", "prove"):
    print("live vs", control, "gains", sorted(outcomes["live"] - outcomes[control]),
          "losses", sorted(outcomes[control] - outcomes["live"]))
