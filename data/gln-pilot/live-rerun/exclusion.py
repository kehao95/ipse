"""Transport the checked impossibility of zero matches between two gln obligations."""
from pathlib import Path
import subprocess

BIN = Path(__file__).resolve().parent / "bin"
HERE = BIN.parent / "exclusion"
HERE.mkdir()
SEARCH = BIN / "ipse-live"
VERIFY = BIN / "ipse"
ASSUMPTIONS = ("given left @Left", "given right @Right",
               "given characterize P @Zero @Disjoint",
               "given eliminate P @Disjoint P @Left P @Right @Empty",
               "given consume P P @Zero @Empty @Reply")
HEADER = ["ipse1 question", *(f"symbol {name} T" for name in
          ("Left", "Right", "Zero", "Disjoint", "Empty", "Waiting", "Reply")), *ASSUMPTIONS]


def run(*command):
    result = subprocess.run(command, check=False, capture_output=True, text=True, cwd=HERE, timeout=20)
    if result.returncode:
        raise RuntimeError(f"{command}: {result.stderr}{result.stdout}")
    return result.stdout


def question(name, target):
    file = HERE / f"{name}.q"
    file.write_text("\n".join([*HEADER, "goal " + target, "end", ""]))
    return file


def execute(link):
    db = HERE / ("linked.ipse" if link else "isolated.ipse")
    candidate = question("zero", "@Zero")
    refutation = question("refutation", "P @Zero @Empty")
    run(SEARCH, "add", db, "source", question("pending", "@Waiting"), "--defer", "consume")
    run(SEARCH, "add", db, "target", question("receive", "@Reply"), "--defer", "left,right,characterize,eliminate")
    run(SEARCH, "candidate", db, "source", "zero", candidate, "Empty", "--search-exclusion")
    run(SEARCH, "candidate", db, "target", "zero", candidate, "Empty")
    if link:
        run(SEARCH, "link", db, "source", "target", "live")
    print(run(SEARCH, "run", db, "--directed", "--steps", "300", "--workers", "1"), end="")
    traces = run(SEARCH, "show", db, "--trace")
    (HERE / ("linked.trace" if link else "isolated.trace")).write_text(traces)
    print(*(line for line in traces.splitlines() if line.startswith(("question=", "candidate ")) or "candidate_result" in line), sep="\n")
    assert "owner=source label=zero state=excluded" in traces
    state = "excluded" if link else "unresolved"
    assert f"owner=target label=zero state={state}" in traces
    if link:
        proof = HERE / "linked.proof"
        run(SEARCH, "exclusion", db, "target", "zero", refutation, proof)
        bundle = HERE / "linked.bundle"
        print(run(VERIFY, "check", refutation, proof, "--save", bundle), end="")
        print(run(VERIFY, "replay", refutation, bundle), end="")
        run(SEARCH, "withdraw", db, "target", "no_right", "right")
        run(SEARCH, "run", db, "--steps", "300", "--workers", "1")
        withdrawn = run(SEARCH, "show", db)
        assert "owner=no_right label=zero state=unresolved" in withdrawn
        (HERE / "withdrawn.trace").write_text(withdrawn)
        return proof.read_text()


def replay_lean(proof):
    line = next(line for line in proof.splitlines() if line.startswith("term "))
    tokens = iter(line[5:].split())
    names = {
        "@Zero": "(pairs (a ::ₘ A) (a ::ₘ B) = 0)", "@Empty": "False",
        "@Disjoint": "(Disjoint (a ::ₘ A) (a ::ₘ B))",
        "@Left": "(a ∈ a ::ₘ A)", "@Right": "(a ∈ a ::ₘ B)",
        "@left": "(Multiset.mem_cons_self a A)", "@right": "(Multiset.mem_cons_self a B)",
        "@characterize": "pairs_eq_zero.mp",
        "@eliminate": "(fun hd ha hb => Multiset.disjoint_left.mp hd ha hb)",
    }

    def render(bound=()):
        tag = next(tokens)
        if tag == "A":
            return f"({render(bound)} {render(bound)})"
        if tag == "L":
            domain = render(bound)
            local = f"h{len(bound)}"
            return f"(fun ({local} : {domain}) => {render(bound + (local,))})"
        if tag.startswith("#"):
            return bound[int(tag[1:])]
        return names[tag]

    term = render()
    assert next(tokens, None) is None
    source = HERE / "Replay.lean"
    source.write_text(f"""import MultisetPairs
open Multiset SectionsAndComplements.Close.Gu.Order
theorem pairs_cons_nonzero {{α : Type}} (a : α) (A B : Multiset α) :
    pairs (a ::ₘ A) (a ::ₘ B) ≠ 0 :=
  {term}
#print axioms pairs_cons_nonzero
""")
    print(run("lean", "+leanprover/lean4:v4.34.1", "-DwarningAsError=true", source), end="")


execute(False)
replay_lean(execute(True))
