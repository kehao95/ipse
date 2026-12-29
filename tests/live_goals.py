"""Exercise goal-directed dispatch, shared requests, and late evidence."""
from contextlib import closing
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

live, checker = (Path(p).resolve() for p in sys.argv[1:])


def invoke(*args):
    p = subprocess.run(args, capture_output=True, text=True, timeout=30)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    return p.stdout


def rows(db, query):
    with closing(sqlite3.connect(db)) as conn:
        return conn.execute(query).fetchall()


def add(db, name, goal, declarations, *args):
    file = db.parent / f"{name}.q"
    file.write_text("\n".join(["ipse1 question", *declarations, f"goal @{goal}", "end", ""]))
    invoke(live, "add", db, name, file, *args)
    return file


def run(db, *args):
    return invoke(live, "run", db, "--workers", "1", *args)


def route_pairs(db):
    return rows(db, """select target.head, premise.head from request_routes e
        join requests target on target.id=e.target
        join requests premise on premise.id=e.premise order by e.job""")


def exercise(directory):
    base = [f"symbol {t} T" for t in ["A", "B", "C", "D", "G", "H", "X", "Y", "Pending"]]
    rules = ["given f P @A @C", "given g P @C @G", "given alternate P @A @G",
             "given h P @B @D", "given k P @D @H", "given cycle P @C @A"]
    late = ["given supply P @X @A", "given recipe P @Y P @A @G",
            "given x @X", "given y @Y"]
    for goal, expected in [("G", {"G", "C", "A"}), ("H", {"H", "D", "B"})]:
        case = directory / goal
        case.mkdir()
        db = case / "work.ipse"
        q = add(db, "local", goal, base + rules + late, "--defer", "supply,recipe,x,y")
        run(db)
        assert "issued=0 " in run(db, "--directed", "--steps", "0")
        assert "stop=idle " in run(db)
        # The deferred supplies are not active, and a cycle closes no proof.
        assert set(rows(db, "select head from requests")) == {(x,) for x in expected}
        assert not rows(db, "select 1 from answers")
        assert set(route_pairs(db)) == (
            {("G", "C"), ("G", "A"), ("C", "A"), ("A", "C")} if goal == "G"
            else {("H", "D"), ("D", "B")}
        )
        assert "issued=0 " in run(db)
        if goal == "H":
            continue

        saved = case / "saved.ipse"
        invoke(live, "backup", db, saved)
        # A later checked A → G comes from recipe(y); A itself comes from
        # supply(x). The existing G and A requests must accept that route.
        add(saved, "producer", "Pending", base + late)
        invoke(live, "link", saved, "producer", "local", "live")
        run(saved, "--until", "local")
        assert rows(saved, "select 1 from answers where owner='local'")
        # Drain a bounded slice since cycle is now supplied and can keep growing.
        run(saved, "--steps", "220")
        assert rows(saved, """select 1 from request_routes r join items i on i.id=r.rule
            join requests q on q.id=r.target where q.owner='local' and q.head='G'
            and i.origin='import'""")
        assert rows(saved, """select 1 from jobs j join uses u on u.job=j.id
            join request_routes r on r.rule=u.first_arg
            join requests q on q.id=r.target
            where j.kind='apply' and j.urgent=1 and q.owner='local'""")
        assert rows(saved, "select count(*) from requests where owner='local' and head='A'") == [(1,)]
        proof = case / "local.proof"
        bundle = case / "local.bundle"
        invoke(live, "proof", saved, "local", q, proof)
        invoke(checker, "check", q, proof, "--save", bundle)
        invoke(checker, "replay", q, bundle)


with tempfile.TemporaryDirectory(prefix="ipse-goals-") as tmp:
    exercise(Path(tmp))
