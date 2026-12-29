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
    q = add(db, "D", common + ["given c @A", "symbol R T", "given h P @C @R"],
            "C", "--defer", "f,g")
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
    assert rows(db, """select 1 from uses u
        join items old on u.first_arg=old.id join items late on u.second_arg=late.id
        where u.operation='compose' and old.owner='D' and old.origin='seed'
          and old.need='C' and late.owner='D' and late.origin='import'""")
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


def indexed_chain(db):
    # Compare the ordered seed pairs with exhaustive enumeration. Derived
    # rules can keep growing, so restrict this comparison to the initial cut.
    types = [f"T{i}" for i in range(65)]
    add(db, "chain", [f"symbol {t} T" for t in types] + ["symbol Pending T"] +
        [f"given r{i} P @{x} @{y}" for i, (x, y) in enumerate(zip(types, types[1:]))],
        "Pending")
    run(db)
    seeds = rows(db, """select a.item,a.need,a.result from active a
        join items i on a.item=i.id where i.origin='seed' and a.need!=''""")
    assert len(seeds) == 64
    expected = {(outer, inner) for outer, need, _ in seeds
                for inner, _, result in seeds if need == result}
    assert len(expected) == 63
    run(db, "--compose", "--steps", "0")
    for _ in range(50):
        run(db, "--steps", "8")
        actual = rows(db, """select f.id,x.id,u.item from jobs j
            join items f on f.origin='seed'
            join items x on x.origin='seed' and j.payload=f.id||' '||x.id
            left join uses u on u.job=j.id where j.kind='compose'""")
        if len(actual) >= len(expected) and all(item for _, _, item in actual):
            break
    assert {(f, x) for f, x, _ in actual} == expected
    assert all(item for _, _, item in actual)


def indexed_pages(db):
    # A later input alias must match every earlier result. The alias is
    # deliberately indexed conservatively.
    decls = [f"symbol A{i} T" for i in range(34)]
    decls += ["symbol B T", "symbol C T", "symbol Pending T", "def Alias T @B"]
    decls += [f"given f{i} P @A{i} @B" for i in range(34)]
    decls += ["given g P @Alias @C"]
    add(db, "pages", decls, "Pending")
    run(db)
    run(db, "--compose", "--steps", "0")
    def pending_page():
        return rows(db, """select id from jobs where kind='rules' and state='ready'
            and payload like '% inner'""")
    for _ in range(150):
        run(db, "--steps", "1")
        if pending_page():
            break
    assert pending_page()
    saved = db.with_suffix(".saved.ipse")
    invoke(live, "backup", db, saved)
    assert "stop=idle " in run(saved)
    assert rows(saved, "select count(*) from uses where operation='compose'") == [(34,)]


def dependent_and_self(db):
    decls = ["symbol A T", "symbol C T", "symbol Pending T",
             "symbol F P @A T", "symbol u @A",
             "given f P @A A @F #0", "given g P A @F @u @C",
             "given loop P @C @C", "given l P @A @C"]
    add(db, "dependent", decls, "Pending", "--defer", "u")
    run(db, "--compose", "--steps", "170")
    loop = rows(db, """select item from active where need='C' and result='C'
        and item in (select id from items where origin='seed')""")
    [(loop,)] = loop
    assert rows(db, "select item from uses where operation='compose' and first_arg=? and second_arg=?",
                (loop, loop))
    [(f,)] = rows(db, "select item from active where need='A' and result='F' AND item IN (SELECT id FROM items WHERE origin='seed')")
    [(g,)] = rows(db, "select item from active where need='F' and result='C' AND item IN (SELECT id FROM items WHERE origin='seed')")
    [(job,)] = rows(db, "select id from jobs where kind='compose' and payload=?", (f"{g} {f}",))
    assert not rows(db, "select 1 from uses where job=?", (job,))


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
    indexed_chain(pathlib.Path(tmp) / "chain.ipse")
    indexed_pages(pathlib.Path(tmp) / "indexed-pages.ipse")
    dependent_and_self(pathlib.Path(tmp) / "dependent.ipse")
    distill(pathlib.Path(tmp) / "distill.ipse")
