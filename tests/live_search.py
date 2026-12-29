"""Run real workspace commands and check exported terms in a separate process."""
import itertools
import pathlib
import sqlite3
import subprocess
import sys
import tempfile
from contextlib import closing

live, check = (str(pathlib.Path(arg).resolve()) for arg in sys.argv[1:])


def invoke(*args, code=0):
    p = subprocess.run(args, capture_output=True, text=True, timeout=30)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout


def rows(db, sql, args=()):
    with closing(sqlite3.connect(db)) as c:
        return c.execute(sql, args).fetchall()


def question(path, decls, goal):
    path.write_text("ipse1 question\n" + "\n".join(decls) + "\ngoal " + goal + "\nend\n")
    return path


def replay(db, name, q, out, *args):
    report = invoke(live, "proof", db, name, q, out, *args)
    bundle = out.with_suffix(".bundle")
    invoke(check, "check", q, out, "--save", bundle)
    invoke(check, "replay", q, bundle)
    return report


def diamond(d, compact):
    db = d / "D.ipse"
    inputs = ["symbol A T", "symbol B T", "symbol C T", "symbol G T",
              "given f P @A @C", "given g P @B @C", "given k P @C @G",
              "given a @A", "given b @B"]
    q = question(d / "D.q", inputs, "@G")
    invoke(live, "add", db, "D", q, *(["--compact"] if compact else []))
    invoke(live, "run", db, "--workers", "3")
    if compact:
        assert len(rows(db, "select item from answers")) == 1
        pending = rows(db, "select item from folded where state='pending'")
        assert len(pending) == 1
        invoke(live, "refine", db, "D")
        # Cut just after publication of the distinction and before notification.
        invoke(live, "run", db, "--steps", "1")
        assert rows(db, "select new_item from distinctions") == pending
        assert rows(db, "select count(*) from answers") == [(1,)]
        invoke(live, "run", db, "--workers", "2")
    assert rows(db, "select count(*) from answers") == [(2,)]
    # Check the causal edge, not just the existence of two G proofs.
    found = rows(db, """
        select x.keep,x.lost,x.job,i.job from distinctions x
        join items v on v.id=x.new_item join items i on i.right_id=v.id
        join answers s on s.item=i.id where v.head='C'
    """)
    assert len(found) == 1, found
    keep, lost, split, child = found[0]
    assert split < child and set(keep.split()).isdisjoint(lost.split())
    assert len(set(lost.split()) & {"a", "b"}) == 1
    for x in "ab":
        replay(db, "D", q, d / (x + ".p"), "--avoid", x)
    invoke(live, "proof", db, "D", q, d / "none.p", "--avoid", "a,b", code=2)
    for mask in ("a", "b", "a,b"):
        name = "v" + mask.replace(",", "")
        reduced = [line for line in inputs if line.split()[1] not in mask.split(",")]
        new_q = question(d / (name + ".q"), reduced, "@G")
        invoke(live, "withdraw", db, "D", name, mask)
        invoke(live, "run", db, "--workers", "2")
        invoke(live, "proof", db, name, q, d / "wrong", code=1)
        if mask == "a,b":
            invoke(live, "proof", db, name, new_q, d / "none.p", code=2)
        else:
            replay(db, name, new_q, d / (name + ".p"))
    # Invalidating an imported answer must not turn a DB bit into evidence.
    with closing(sqlite3.connect(db)) as c:
        c.execute("update answers set bundle=replace(bundle, 'term A @k', 'term A @g') where owner='D'")
        c.commit()
    invoke(live, "proof", db, "D", q, d / "forged", code=1)
    assert not (d / "forged").exists()


def transfer(d, order):
    db = d / "L.ipse"
    common = ["symbol A T", "symbol B T", "symbol C T",
              "given f P @A @B", "given g P @B @C"]
    producer = question(d / "S.q", common + ["symbol Never T", "given a @A"], "@Never")
    consumer = question(d / "D.q", common + ["symbol R T", "given b @A", "given k P @C @R"], "@R")
    invoke(live, "add", db, "D", consumer, "--defer", "f,g")
    if order != "same":
        invoke(live, "run", db)
        invoke(live, "proof", db, "D", consumer, d / "early", code=2)
    invoke(live, "add", db, "S", producer)
    if order == "permission-last":
        invoke(live, "run", db, "--workers", "2")
        invoke(live, "proof", db, "D", consumer, d / "early", code=2)
    invoke(live, "link", db, "S", "D")
    invoke(live, "run", db, "--workers", "3")
    invoke(live, "proof", db, "S", producer, d / "never", code=2)
    replay(db, "D", consumer, d / "use.p")
    # The selected R proof applied k to a new C, built via a checked
    # abstraction of a source subproof, at b instead of the hidden a.
    uses = rows(db, """
        select src.origin,le.origin,imp.origin,recv.origin,root.origin
        from answers ans join items root on root.id=ans.item
        join items recv on root.right_id=recv.id join items imp on recv.left_id=imp.id
        join items le on imp.left_id=le.id join items src on le.left_id=src.id
        where ans.owner='D' and src.owner='S' and le.owner='S' and imp.owner='D'
    """)
    assert ("apply","extract","import","apply","apply") in uses, uses
    assert "@a " not in (d / "use.p").read_text()


def late_import(d):
    db = d / "late.ipse"
    base = ["symbol A T", "symbol B T", "given f P @A @B", "given a @A"]
    parent = question(d / "p.q", base + ["given cut @A"], "@B")
    revised = question(d / "revision.q", base, "@B")
    source = question(d / "source.q", base + ["symbol Never T"], "@Never")
    invoke(live, "add", db, "P", parent, "--defer", "f")
    invoke(live, "withdraw", db, "P", "R", "cut")
    invoke(live, "run", db, "--workers", "2")
    invoke(live, "proof", db, "R", revised, d / "early", code=2)
    invoke(live, "add", db, "S", source)
    invoke(live, "link", db, "S", "P", "instances")
    invoke(live, "run", db, "--workers", "3")
    replay(db, "R", revised, d / "rev.p")
    assert rows(db, """select 1 from items c join items p on p.id=c.left_id
        where c.owner='R' and p.owner='P' and c.origin='import' and p.origin='import'""")
    invoke(live,"proof",db,"R",revised,d/"fake","--avoid","cut",code=1)


def late_nested(d):
    db = d / "late-nested.ipse"
    base = ["symbol A T", "symbol B T", "symbol C T", "given f P @A @B"]
    producer = question(d / "src.q", base + ["given a @A","symbol Never T"], "@Never")
    consumer = question(d / "dst.q", base + ["symbol X T","given g P @B @C",
                        "given u P P @A @C @X"], "@X")
    invoke(live, "add", db, "D", consumer, "--defer", "f")
    invoke(live, "run", db)
    invoke(live, "proof", db, "D", consumer, d / "no", code=2)
    invoke(live, "add", db, "S", producer)
    invoke(live, "link", db, "S", "D")
    invoke(live, "run", db, "--workers", "3")
    replay(db, "D", consumer, d / "nested-late.p")
    assert rows(db, "select 1 from jobs where kind='wake' and state='done'")
    assert rows(db, "select 1 from items where owner='D' and origin='seek'")


def pages(d):
    db = d / "pages.ipse"
    rules = ["symbol X T", "symbol Y T"] + [f"given f{i} P @X @Y" for i in range(37)]
    q = question(d / "many.q", rules + ["given x @X"], "@Y")
    invoke(live, "add", db, "src", q)
    invoke(live, "run", db, "--workers", "1")
    assert rows(db, "select count(*) from answers") == [(37,)]
    invoke(live, "add", db, "dst", q, "--defer", ",".join(f"f{i}" for i in range(37)))
    invoke(live, "link", db, "src", "dst", "instances")
    invoke(live, "run", db, "--steps", "1")
    invoke(live, "run", db, "--workers", "3")
    assert rows(db, "select count(*) from answers where owner='dst'") == [(37,)]
    replay(db,"dst",q,d/"last.p","--avoid",",".join(f"f{i}" for i in range(36)))


def controls(d):
    db = d / "controls.ipse"
    base = ["symbol D T", "symbol L P @D T", "symbol R P @D T", "symbol G T",
            "given k P @D P A @L #0 P A @R #0 @G", "given a @D", "given b @D",
            "given l A @L @a"]
    for name, witness in (("good","a"), ("bad","b")):
        q = question(d / name, base + ["given r A @R @" + witness], "@G")
        invoke(live, "add", db, name, q)
    cycle = question(d / "cycle", ["symbol A T","symbol B T",
                                   "given r P @A @B","given s P @B @A"], "@A")
    invoke(live, "add", db, "cycle", cycle)
    assert "issued=0" in invoke(live, "run", db, "--bytes", "1")
    assert "issued=1" in invoke(live, "run", db, "--workers", "5", "--steps", "1")
    invoke(live, "run", db, "--workers", "4")
    replay(db, "good", d / "good", d / "good.p")
    for name in ("bad", "cycle"):
        invoke(live, "proof", db, name, d / name, d / "no", code=2)
    nested = question(d / "nested", ["symbol A T","symbol B T","symbol C T","symbol X T",
                                     "given f P @A @B","given g P @B @C",
                                     "given use P P @A @C @X"], "@X")
    invoke(live,"add",db,"nested",nested)
    invoke(live,"run",db,"--workers","2")
    replay(db,"nested",nested,d/"nested.p")
    assert rows(db,"select 1 from items where owner='nested' and origin='seek'")
    alias = question(d / "alias", ["symbol A T","symbol B T","symbol C T","symbol X T",
                                  "def Transform T P @A @C", "given f P @A @B", "given g P @B @C",
                                  "given use P @Transform @X"], "@X")
    invoke(live,"add",db,"alias",alias)
    invoke(live,"run",db,"--workers","2")
    replay(db,"alias",alias,d/"alias.p")
    # These routes depend on the same supply. Removing it loses both.
    shared = question(d/"shared", ["symbol A T", "symbol C T","symbol Y T","given a @A",
                                    "given l P @A @C","given r P @A @C","given t P @C @Y"], "@Y")
    invoke(live,"add",db,"shared",shared)
    invoke(live,"run",db)
    invoke(live,"proof",db,"shared",shared,d/"none","--avoid","a",code=2)


with tempfile.TemporaryDirectory(prefix="ipse-search-") as tmp:
    for i, (test, mode) in enumerate(itertools.chain(
        ((diamond, v) for v in (False, True)),
        ((transfer, v) for v in ("same", "receiver-first", "permission-last")),
    )):
        folder = pathlib.Path(tmp) / str(i)
        folder.mkdir()
        test(folder, mode)
    controls(pathlib.Path(tmp))
    late_import(pathlib.Path(tmp))
    pages(pathlib.Path(tmp))
    late_nested(pathlib.Path(tmp))
print("Live search passed: in-flight extraction, permission order, counterexample repair, withdrawal, binding and tamper controls.")
