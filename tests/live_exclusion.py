"""A checked local exclusion must cross an authorized link before either root closes."""
from contextlib import closing
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

live, checker = (Path(arg).resolve() for arg in sys.argv[1:3])
check_lean = sys.argv[3:] == ["--lean"]


def call(*args, code=0):
    result = subprocess.run(args, capture_output=True, text=True, timeout=40)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout


def rows(db, sql):
    with closing(sqlite3.connect(db)) as connection:
        return connection.execute(sql).fetchall()


def run(db, *args):
    return call(live, "run", db, "--workers", "1", *args)


base = [f"symbol {name} T" for name in
        ("Empty", "First", "Second", "Third", "S1", "S2", "S3", "All", "Pair", "Claim", "Reply")]
base += [
    "given cover P P @S1 @Empty P P @S2 @Empty P P @S3 @Empty @Empty",
    "given off1 P @S1 P @First @Empty",
    "given off2 P @S2 P @Second @Empty",
    "given off3 P @S3 P @Third @Empty",
    "given first P @All @First", "given second P @All @Second", "given third P @All @Third",
    "given all P @First P @Second P @Third @All",
    "given pair P @First P @Second @Pair",
    "given claim P P @First P @Second @Empty P P @First P @Third @Empty "
    "P P @Second P @Third @Empty @Claim",
    "given reply P P @All @Empty @Reply",
]
physical = "cover,off1,off2,off3,first,second,third"


def qfile(directory, name, goal, decls=base):
    f = directory / f"{name}.q"
    f.write_text("\n".join(["ipse1 question", *decls, f"goal {goal}", "end", ""]))
    return f


def independent(db, owner, label, path, question):
    proof = path / f"{owner}.proof"
    bundle = path / f"{owner}.bundle"
    call(live, "exclusion", db, owner, label, question, proof)
    call(checker, "check", question, proof, "--save", bundle)
    call(checker, "replay", question, bundle)
    return proof.read_text()


def lean_replay(path, proof):
    # Map the finite case split and the original constructors to Lean.
    # The term replacing NATIVE_TERM comes from the exported exclusion.
    constants = {
        "@Empty": "False", "@All": "(one && two && three = true)",
        "@First": "(one = true)", "@Second": "(two = true)", "@Third": "(three = true)",
        "@S1": "(switch = .first)", "@S2": "(switch = .second)", "@S3": "(switch = .third)",
        "@cover": "cover", "@off1": "off1", "@off2": "off2", "@off3": "off3",
        "@first": "get1", "@second": "get2", "@third": "get3",
    }
    expression = next(line[5:] for line in proof.splitlines() if line.startswith("term "))
    tokens = iter(expression.split())

    def render(bound=()):
        tag = next(tokens)
        if tag == "A":
            return f"({render(bound)} {render(bound)})"
        if tag == "L":
            ty = render(bound)
            name = f"x{len(bound)}"
            return f"(fun ({name} : {ty}) => {render(bound + (name,))})"
        if tag.startswith("#"):
            return bound[int(tag[1:])]
        return constants[tag]

    term = render()
    assert next(tokens, None) is None
    source = """inductive Switch
  | first | second | third

theorem no_all_lit (switch : Switch) (one two three : Bool)
    (h1 : switch = .first → one = false)
    (h2 : switch = .second → two = false)
    (h3 : switch = .third → three = false) :
    (one && two && three = true) → False := by
  have cover (a : switch = .first → False) (b : switch = .second → False)
      (c : switch = .third → False) : False := by
    cases switch with
    | first => exact a rfl
    | second => exact b rfl
    | third => exact c rfl
  have off1 (s : switch = .first) (on : one = true) : False := by simp [h1 s] at on
  have off2 (s : switch = .second) (on : two = true) : False := by simp [h2 s] at on
  have off3 (s : switch = .third) (on : three = true) : False := by simp [h3 s] at on
  have bits (x y z : Bool) : (x && y && z = true) → x = true ∧ y = true ∧ z = true := by
    cases x <;> cases y <;> cases z <;> simp
  have get1 (lit : one && two && three = true) : one = true := (bits one two three lit).1
  have get2 (lit : one && two && three = true) : two = true := (bits one two three lit).2.1
  have get3 (lit : one && two && three = true) : three = true := (bits one two three lit).2.2
  exact NATIVE_TERM

#print axioms no_all_lit
""".replace("NATIVE_TERM", term)
    lean = path / "Exclusion.lean"
    lean.write_text(source)
    verdict = call("lean", "+leanprover/lean4:v4.36.0", "-DwarningAsError=true", lean)
    assert "sorryAx" not in verdict
    print(verdict, end="")



def exercise(path):
    db = path / "lamps.ipse"
    source = qfile(path, "source", "@Claim")
    receive = qfile(path, "receive", "@Reply")
    case = qfile(path, "case", "@All")
    all_excluded = qfile(path, "all-excluded", "P @All @Empty")
    different = qfile(path, "different", "@Pair")
    call(live, "add", db, "src", source, "--defer", "reply")
    call(live, "add", db, "dst", receive, "--defer", physical + ",claim")
    call(live, "candidate", db, "src", "whole", case, "Empty", "--search-exclusion")
    assert "stop=idle " in run(db)
    proof = independent(db, "src", "whole", path, all_excluded)
    assert all(f"@off{i}" in proof for i in range(1, 4))
    if check_lean:
        lean_replay(path,proof)
    assert not rows(db, "select 1 from answers")
    first = path / "first.ipse"
    call(live, "backup", db, first)
    call(live, "link", first, "src", "dst", "live")
    # Register after the new link so existing items and yet-to-arrive items
    # can both service the same pair of outstanding candidates.
    call(live, "candidate", first, "dst", "whole", case, "Empty")
    call(live, "candidate", first, "dst", "pair", different, "Empty")
    assert "stop=idle " in run(first)
    trace = call(live, "show", first, "--trace")
    assert "owner=dst label=whole state=excluded" in trace
    assert "owner=dst label=pair state=unresolved" in trace
    assert rows(first, "select distinct owner from answers") == [("dst",)]
    assert rows(first, """select i.left_id from candidate_results r
        join candidate_queries q on q.id=r.candidate join items i on i.id=r.item
        join items source on source.id=i.left_id
        where q.owner='dst' and q.label='whole' and r.sense='exclusion'
          and i.origin='import' and source.owner='src'""")
    assert rows(first, """select 1 from candidate_paused p join candidate_queries q on q.id=p.candidate
        where q.owner='dst' and q.label='whole'""")
    independent(first, "dst", "whole", path, all_excluded)
    call(live, "exclusion", first, "dst", "whole", different, path / "wrong.proof", code=1)
    reply = path / "reply.proof"
    call(live, "proof", first, "dst", receive, reply)
    call(checker, "check", receive, reply)
    assert "@reply " in reply.read_text() and "@cover " in reply.read_text()

    call(live, "withdraw", first, "dst", "without_off3", "off3")
    assert "stop=idle " in run(first)
    assert not rows(first, "select 1 from answers where owner='without_off3'")
    assert "owner=without_off3 label=whole state=unresolved" in call(live, "show", first)

    # In an explicitly inconsistent environment, retain the checked witness
    # and exclusion instead of letting the last publication erase one side.
    inconsistent = base + ["given impossible @All"]
    conflict = qfile(path, "conflict", "@Claim", inconsistent)
    conflict_case = qfile(path, "conflict-case", "@All", inconsistent)
    call(live, "add", first, "both", conflict, "--defer", physical + ",reply,claim,all,pair")
    call(live, "candidate", first, "both", "whole", conflict_case, "Empty")
    call(live, "link", first, "src", "both", "live")
    assert "stop=idle " in run(first)
    assert "owner=both label=whole state=conflict" in call(live, "show", first)
    assert rows(first, """select distinct sense from candidate_results r
        join candidate_queries q on q.id=r.candidate where q.owner='both' order by sense""") == [
            ("exclusion",), ("witness",),
        ]


with tempfile.TemporaryDirectory(prefix="ipse-exclusion-") as tmp:
    exercise(Path(tmp))
