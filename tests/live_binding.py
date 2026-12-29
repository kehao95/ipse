"""Check that durable continuations carry one witness through all inputs."""
from contextlib import closing
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

live, checker = (Path(p).resolve() for p in sys.argv[1:])


def invoke(*args):
    return subprocess.check_output(args, text=True, timeout=30)


def rows(db, sql):
    with closing(sqlite3.connect(db)) as conn:
        return conn.execute(sql).fetchall()


def add(db, name, goal, declarations, defer):
    file = db.parent / f"{name}.q"
    file.write_text("\n".join(["ipse1 question", *declarations, f"goal {goal}", "end", ""]))
    invoke(live, "add", db, name, file, "--defer", defer)
    return file


def run(db, *args):
    result = invoke(live, "run", db, "--workers", "1", *args)
    assert "stop=idle " in result, result


def replay(db, name, q):
    proof, bundle = (db.parent / f"{name}.{ext}" for ext in ("proof", "bundle"))
    invoke(live, "proof", db, name, q, proof)
    invoke(checker, "check", q, proof, "--save", bundle)
    invoke(checker, "replay", q, bundle)
    return proof.read_text()


def exercise(path, order):
    path.mkdir()
    db = path / "work.ipse"
    declarations = ["symbol D T", "symbol A P @D T", "symbol B P @D T", "symbol G T",
                    "symbol X T", "symbol Y T", "symbol Pending T", "symbol u @D", "symbol v @D",
                    "given both P @D P A @A #0 P A @B #0 @G", "given left A @A @u",
                    "given bad P @X A @B @v", "given good P @X A @B @u",
                    "given alternate P @Y P A @B @v @G", "given x @X", "given y @Y"]
    q = add(db, "receive", "@G", declarations, "bad,good,alternate,x,y")
    run(db, "--directed")
    assert rows(db, "select 1 from requests where owner='receive' and question like '%goal A @B @u%'")
    assert not rows(db, "select 1 from answers")
    saved = path / "saved.ipse"
    invoke(live, "backup", db, saved)
    # Neither producer proves G. They only export the selected condition.
    for name in order:
        omit = dict(bad="good,alternate,y", good="bad,alternate,y", alt="bad,good,x")
        add(saved, name, "@Pending", declarations, "both,left," + omit[name])
        invoke(live, "link", saved, name, "receive", "live")
        run(saved)
        if name == "bad" and order[0] == "bad":
            assert not rows(saved, "select 1 from answers")
        if name == "good":
            proof = replay(saved, "receive", q)
            assert "@both" in proof and "@left" in proof and "@good" in proof
            assert "@bad" not in proof
    # A same-head but wrong-index input was considered and could not fill.
    assert rows(saved, """select 1 from request_dispatch d join jobs j on j.id=d.job
        join items i on i.id=d.input join requests q on q.id=d.target
        left join uses u on u.job=j.id
        where q.owner='receive' and i.origin='import' and i.support like '% bad %'
          and j.state='done' and u.item is null""")
    # The valid fill has a local result and a foreign publication as its cause.
    assert rows(saved, """select 1 from request_dispatch d join uses applied on applied.job=d.job
        join answers a on a.item=applied.item join items i on i.id=d.input
        join items source on source.id=i.left_id
        where a.owner='receive' and source.owner='good' and i.origin='import'""")
    invoke(live, "withdraw", saved, "receive", "revised", "left")
    run(saved)
    # Reconstruct the exact immutable revision independently of the workspace.
    revised = path / "revised.q"
    revised.write_text(q.read_text().replace("given left A @A @u\n", ""))
    proof = replay(saved, "revised", revised)
    assert "@alternate" in proof and "@left" not in proof


with tempfile.TemporaryDirectory(prefix="ipse-binding-") as tmp:
    exercise(Path(tmp) / "wrong-first", ("bad", "good", "alt"))
    exercise(Path(tmp) / "right-first", ("good", "bad", "alt"))
