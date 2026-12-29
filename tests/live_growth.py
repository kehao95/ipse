"""Exercise persistent rule composition and online distillation with a single worker."""
import pathlib
import sqlite3
import subprocess
import sys
import tempfile
from contextlib import closing

live, checker = (pathlib.Path(p).resolve() for p in sys.argv[1:])
common = ["symbol A T", "symbol B T", "symbol C T", "given f P @A @B", "given g P @B @C"]


def invoke(*args, code=0):
    p = subprocess.run(args, capture_output=True, text=True, timeout=30)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout


def rows(db, sql, args=()):
    with closing(sqlite3.connect(db)) as c:
        return c.execute(sql, args).fetchall()


def add(db, name, decls, goal, *options):
    q = db.parent / (name + ".q")
    q.write_text("ipse1 question\n" + "\n".join(decls) + "\ngoal @" + goal + "\nend\n")
    invoke(live, "add", db, name, q, *options)
    return q


def run(db, *options):
    return invoke(live, "run", db, "--workers", "1", *options)


def resume(db, flag):
    assert "issued=0 " in run(db, flag, "--steps", "0")
    assert "backfill_job=" in invoke(live, "show", db, "--trace")
    assert "issued=1 " in run(db, flag, "--steps", "1")
    assert rows(db, "select 1 from jobs where state='ready'")
    snapshot = db.with_suffix(".saved.ipse")
    invoke(live, "backup", db, snapshot)
    assert "stop=idle " in run(snapshot)  # no flag on restart
    return snapshot


def replay(db, name, q):
    proof = q.with_suffix(".proof")
    bundle = q.with_suffix(".bundle")
    invoke(live, "proof", db, name, q, proof)
    invoke(checker, "check", q, proof, "--save", bundle)
    invoke(checker, "replay", q, bundle)


def compose(db):
    add(db, "S", common + ["symbol Never T"], "Never")
    q = add(db, "D", common + ["given c @A"], "C", "--defer", "f,g")
    run(db)  # old active rules, no A on the source side
    assert not rows(db, "select 1 from answers")
    db = resume(db, "--compose")
    assert rows(db, "select 1 from items where owner='S' and origin='compose'")
    assert not rows(db, "select 1 from answers")
    invoke(live, "link", db, "S", "D", "live")
    run(db)
    assert rows(db, """select 1 from answers a join items ans on a.item=ans.id
        join items imp on ans.left_id=imp.id join items src on imp.left_id=src.id
        where a.owner='D' and ans.origin='apply' and imp.origin='import'
          and src.owner='S' and src.origin='compose'""")
    replay(db, "D", q)
    assert "issued=0 " in run(db, "--compose")


def paged_cut(db):
    # The first 32 old rules cannot finish the path. The last two can.
    decls = ["symbol A T", "symbol B T", "symbol C T", "symbol Pending T"]
    decls.extend(f"given t{i} P @A @C" for i in range(32))
    add(db, "old", decls + common[3:], "Pending")
    run(db)
    assert "issued=1 " in run(db, "--compose", "--steps", "1")
    assert rows(db, "select 1 from jobs where kind='backfill' and state='ready'")
    snapshot = db.with_suffix(".saved.ipse")
    invoke(live, "backup", db, snapshot)
    assert "stop=idle " in run(snapshot, "--compose")
    assert rows(snapshot, "select support from items where origin='compose'") == [("A B C f g",)]
    assert not rows(snapshot, "select 1 from answers")


def distill(db):
    q = add(db, "good", common + ["given c @A"], "C", "--defer", "f,g")
    bad = add(db, "bad", common[:-1] + ["given c @A"], "C", "--defer", "f")
    for name, fn in [("Left", "u"), ("Right", "v")]:
        # The private conversion cannot be imported. Only their shared
        # suffix g(f(_)) can transfer, and only where both rules exist.
        add(db, name, common + ["symbol Never T", f"symbol {name} T",
                                f"given {fn} P @{name} @A", f"given x @{name}"], "Never")
        for dest in ("good", "bad"):
            invoke(live, "link", db, name, dest, "live")
        if name == "Left":
            run(db)
            db = resume(db, "--distill")
            assert not rows(db, "select 1 from answers")

    assert "stop=idle " in run(db)
    assert rows(db, "select distinct owner from answers") == [("good",)]
    [(law,)] = rows(db, """select distinct d.law from discoveries d
        join jobs pair on pair.id=d.job
        join items x on x.owner='Left' join items y on y.owner='Right'
        join jobs use_law on use_law.kind='law' and use_law.payload=d.law||' good'
        join items fn on fn.job=use_law.id and fn.origin='law'
        join items ans on ans.left_id=fn.id and ans.origin='apply'
        join answers a on a.item=ans.id and a.owner='good'
        where pair.payload='good '||x.id||' '||y.id and x.origin='apply' and y.origin='apply'""")
    export = db.parent / "evidence"
    invoke(live, "theory", db, str(law), export)
    invoke(checker, "replay", export / "law.question", export / "law.bundle")
    replay(db, "good", q)
    invoke(live, "use", db, str(law), "bad", code=1)
    invoke(live, "proof", db, "bad", bad, db.parent / "bad.proof", code=2)
    assert "issued=0 " in run(db, "--distill")


with tempfile.TemporaryDirectory(prefix="ipse-growth-") as tmp:
    compose(pathlib.Path(tmp) / "compose.ipse")
    paged_cut(pathlib.Path(tmp) / "paged.ipse")
    distill(pathlib.Path(tmp) / "distill.ipse")
