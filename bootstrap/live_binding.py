"""Build an Ipse proof of C, then recheck the original Lean declaration."""
from pathlib import Path
import sqlite3
import subprocess
import sys

binary, out = (Path(x).resolve() for x in sys.argv[1:])
root = Path(__file__).resolve().parent.parent
out.mkdir()
db = out / "binding.ipse"


def native(tool, *args):
    return subprocess.check_output([binary / tool, *args], text=True, timeout=30)


def run(*args):
    result = native("ipse-live", "run", db, "--workers", "1", *args)
    assert "stop=idle " in result, result


def store(name, goal, defer):
    q = out / f"{name}.q"
    q.write_text(f"""ipse1 question
symbol Request T
symbol Fee T
symbol Allowed T
symbol Leaf P @Request P @Fee T
symbol Tree P @Request P @Fee T
symbol FeeEq P @Fee P @Fee T
symbol Answer P @Request T
symbol Pending T
given request @Request
given fee @Fee
given available @Allowed
given ok A A @Leaf @request @fee
given leaf P @Allowed P @Request P @Fee P A A @Leaf #1 #2 A A @Tree #1 #2
given pack P @Request P @Fee P A A @Tree #0 #1 P A A @FeeEq #1 @fee A @Answer #0
given refl A A @FeeEq @fee @fee
goal {goal}
end
""")
    native("ipse-live", "add", db, name, q, "--defer", defer)
    return q


q = store("C", "A @Answer @request", "leaf")
run("--directed")
waiting = native("ipse-live", "show", db, "--trace")
(out / "waiting.trace").write_text(waiting)
assert "owner=C goal A A @Tree @request @fee" in waiting
assert "question=C candidates=0" in waiting

saved = out / "saved.ipse"
native("ipse-live", "backup", db, saved)
db = saved
store("producer", "@Pending", "ok,pack,refl")
native("ipse-live", "link", db, "producer", "C", "live")
run()
(out / "completed.trace").write_text(native("ipse-live", "show", db, "--trace"))
proof, bundle = out / "C.proof", out / "C.bundle"
native("ipse-live", "proof", db, "C", q, proof)
native("ipse", "check", q, proof, "--save", bundle)
native("ipse", "replay", q, bundle)
with sqlite3.connect(db) as conn:
    assert conn.execute("""select 1 from request_dispatch d join uses u on u.job=d.job
        join request_routes route on route.target=d.target and route.rule=d.rule
        join requests r on r.id=route.premise
        join items tree on tree.id=d.input join items imported on imported.id=tree.left_id
        join items published on imported.left_id=published.id
        where r.owner='C' and imported.origin='import' and published.owner='producer'
          and r.question like '%goal A A @Tree @request @fee%'""").fetchone()

# The emitted application tree uses the local parameters and the original
# constructors. Leave the theorem statement exactly as in bootstrap/cases/C.
names = {
    "@request": "request", "@fee": "fee", "@available": "available", "@ok": "ok",
    "@leaf": "(fun (sub : small ⊆ large) (r : J) (k : ℕ) "
             "(h : book.leaf r small k) => Ipse.Rules.Tree.leaf h sub)",
    "@pack": "(fun (r : J) (k : ℕ) (h : book.Tree large r k) (e : k = fee) => "
             "(⟨k, h, e⟩ : ∃ n, book.Tree large r n ∧ n = fee))",
    "@refl": "(rfl : fee = fee)",
}
term = next(s[5:] for s in proof.read_text().splitlines() if s.startswith("term "))
tokens = iter(term.split())


def lean_term():
    head = next(tokens)
    if head == "A":
        return f"({lean_term()} {lean_term()})"
    return names[head]


body = lean_term()
assert next(tokens, None) is None
original = (root / "bootstrap/cases/C.lean").read_text()
assert original.count("by ipse_prove") == 1
source = original.replace("import Bridge\n", "").replace("by ipse_prove", body)
(out / "C.lean").write_text(source + "\n#print axioms admit_request\n")
print(f"Native proof of C and trace saved in {out}")
