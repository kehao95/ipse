"""Exercise the source selection gate with Lean-checked controls."""
import os
from pathlib import Path
import tempfile

from source_variants import select_source


def check(root, variants, selected):
    root.mkdir()
    baseline = "namespace Check\ntheorem keep : True := by\n  exact True.intro\nend Check\n"
    select_source(root, "SourceCheck", baseline, variants, ["keep"], os.environ["GLN_LEAN_PATH"])
    report = (root / "source-comparison.log").read_text()
    assert f"selected={selected} " in report
    chosen = baseline if selected == "original" else variants[selected]
    assert (root / "SourceCheck.lean").read_text() == chosen
    return report


with tempfile.TemporaryDirectory(prefix="ipse-source-test-") as tmp:
    variants = {
        "bad-proof": "namespace Check\ntheorem keep : True := False.elim trivial\nend Check\n",
        "bad-type": "namespace Check\ndef keep := 0\nend Check\n",
        "bad-authority": "namespace Check\naxiom keep : True\nend Check\n",
        "bad-interface": "namespace Check\ntheorem keep : True := trivial\naxiom extra : False\nend Check\n",
        "smaller": "namespace Check\ntheorem keep : True := trivial\nend Check\n",
    }
    report = check(Path(tmp) / "invalid", variants, "smaller")
    assert all(name + " rejected" in report for name in variants if name.startswith("bad-"))
    longer = variants["smaller"] + "\n-- This variant is longer than the original source.\n"
    check(Path(tmp) / "no-saving", {"longer": longer}, "original")
