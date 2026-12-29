"""Require a causal path from open requests back to a kernel-checked result."""
from contextlib import closing
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

bin_dir = Path(sys.argv[1]).resolve()
live, checker = bin_dir / "ipse-live", bin_dir / "ipse"


def run(*args, code=0):
    result = subprocess.run(args, timeout=30, capture_output=True, text=True)
    assert result.returncode == code, (args, result.stdout, result.stderr)
    return result.stdout


def rows(db, query):
    with closing(sqlite3.connect(db)) as conn:
        return conn.execute(query).fetchall()


def add(db, name, source, *args):
    file = db.parent / (name+".q")
    file.write_text("ipse1 question\n"+source.strip()+"\nend\n")
    run(live, "add", db, name, file, *args)
    return file


def verify(db, name, q):
    proof, bundle = (db.parent / f"{name}.{ext}" for ext in ("proof","bundle"))
    run(live, "proof", db, name, q, proof)
    run(checker, "check", q, proof, "--save", bundle)
    run(checker, "replay", q, bundle)
    return proof.read_text()


atoms = """symbol Z T
symbol A T
symbol B T
symbol G T
given f P @Z @A
given g P @Z @B
given k P @A P @B @G"""
target = atoms+"""
symbol Result T
given use P P @Z @G @Result
goal @Result"""
renamed = """symbol Input T
symbol First T
symbol Second T
symbol Pair T
symbol Result T
given p P @Input @First
given q P @Input @Second
given m P @First P @Second @Pair
given use P P @Input @Pair @Result
goal @Result"""


def exchange(root):
    db = root/"open.db"
    add(db, "left", atoms+"\ngoal @G")
    run(live, "run", db, "--directed")
    assert not rows(db, "select * from answers")
    # Enable after ordinary search is already idle and stop in the middle.
    run(live, "run", db, "--grow", "--steps", "4")
    saved = root/"saved.db"
    run(live, "backup", db, saved)
    run(live, "run", saved, "--steps", "600")
    assert not rows(saved, "select * from answers")
    assert rows(saved, """select * from items where origin='meet' and
        bundle like '%goal P @Z @G%' and support like '% f g k%'""")
    assert rows(saved, """select needed from growth_inputs group by needed
        having count(distinct route)>=2""")
    exported = root/"frontier.ipse"
    run(live, "frontier", saved, "left", exported)
    assert "open=1" in run(bin_dir/"network", exported)
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from explore.generation import check, discover, slice_question
    table = slice_question(exported.read_text(), "left")
    evidence = discover(table)
    assert check(table, evidence) == "blocked"
    slot, = evidence["goals"]["J0"]["repairs"][0]
    labels = [s for s in exported.read_text().splitlines() if s.startswith("node ")]
    assert labels[int(slot[1:])].endswith("goal @Z")
    for name, link in [("receiver","live"),("no","instances"),("late","after-root")]:
        q = add(saved, name, target, "--defer", "f,g,k")
        run(live, "link", saved, "left", name, link)
        if name == "receiver":
            receiver = q
    run(live, "run", saved, "--steps", "1500")
    assert set(rows(saved, "select distinct owner from answers")) == {("receiver",)}
    assert rows(saved, """select * from answers a join items y on y.id=a.item
        join items x on x.id=y.right_id join items original on original.id=x.left_id
        where x.origin='import' and original.origin='meet' and original.owner='left'""")
    proof = verify(saved, "receiver", receiver)
    assert all("@"+k in proof for k in ["use","f","g","k"])
    # Discard source types, names, actual terms, history and discovery process.
    file = root/"method.ipse"
    run(live,"save-methods",saved,"left",file)
    assert "exports=0" in run(bin_dir/"network",file)
    assert "@" not in file.read_text()
    fresh = root/"fresh.db"
    q = add(fresh,"new",renamed)
    run(live,"load-methods",fresh,"new",file)
    run(live,"run",fresh,"--steps","600")
    assert rows(fresh,"""select * from answers a join items y on y.id=a.item
        join items x on x.id=y.right_id join jobs j on j.id=x.job
        join methods m on m.id=cast(j.payload as integer)
        where x.origin='instantiate' and m.source is null""")
    assert "@m" in verify(fresh, "new", q)
    broken = root/"bad.ipse"
    broken.write_text(file.read_text().replace("s0 ","s9 ",1))
    run(live,"load-methods",fresh,"new",broken,code=1)
    # No substitution for a missing second function. A method has no authority.
    wrong = root/"wrong.db"
    add(wrong, "wrong", renamed.replace("given q P @Input @Second\n",""))
    run(live,"load-methods",wrong,"wrong",file)
    run(live,"run",wrong,"--steps","400")
    assert not rows(wrong, "select * from answers")


def joint(root):
    # Separate producers never obtain a root answer. Even their local rules
    # do not cross as seeds. Only the constructed conditional terms can travel.
    db = root/"joint.db"
    left = """symbol Source T
symbol U T
symbol A T
given a P @Source @U
given b P @U @A"""
    right = """symbol V T
symbol B T
given c P @Source @V
given d P @V @B"""
    add(db, "alpha", left+"\ngoal @A")
    add(db, "beta", "symbol Source T\n"+right+"\ngoal @B")
    dst = left+"\n"+right+"""
symbol Result T
symbol Pair T
given intro P @A P @B @Pair
given out P P @Source @Pair @Result
goal @Result"""
    q = add(db, "joint", dst, "--defer", "a,b,c,d")
    run(live,"link",db,"alpha","joint")
    run(live,"run",db,"--grow","--steps","1200")
    assert not rows(db,"select * from answers")
    run(live,"link",db,"beta","joint")
    run(live,"run",db,"--steps","1200")
    assert set(rows(db,"select distinct owner from answers")) == {("joint",)}
    proof = verify(db,"joint",q)
    assert all("@"+k in proof for k in ["a","b","c","d","intro","out"])
    assert rows(db, """select * from items i join answers a on i.id=a.item
        join items arg on i.right_id=arg.id where arg.origin='meet'""")
    assert set(rows(db, """select distinct old.owner from items i join items old
        on old.id=i.left_id where i.owner='joint' and i.origin='import'""")) == {("alpha",),("beta",)}


def dependent(root):
    db = root/"indices.db"
    base = """symbol D T
symbol a @D
symbol b @D
symbol A P @D T
symbol B P @D T
symbol C P @D P @D T
given k P @D P A @A #0 P @D P A @B #2 A A @C #0 #2"""
    add(db,"bind",base+"\ngoal A A @C @a @b")
    run(live,"run",db,"--grow","--steps","600")
    assert rows(db, """select * from items where origin='specialize'
        and bundle like '%goal P A @A @a P A @B @b A A @C @a @b%'""")
    # Both inputs are requested before either has a proof.
    trace = run(live,"show",db,"--trace")
    assert "owner=bind goal A @B @b" in trace and "owner=bind goal A @A @a" in trace
    assert not rows(db,"select * from answers")
    add(db,"diagonal",base.replace("A @C #0 #2","A @C #0 #0")+"\ngoal A A @C @a @b")
    run(live,"run",db,"--steps","600")
    assert not rows(db,"select * from items where owner='diagonal' and origin='specialize'")


def synthesize(root):
    # The whole expression f(x) appears in two unfinished conclusions. Neither
    # P(f(x)) nor Q(f(x)) is available to forward application.
    source = """symbol X T
symbol D T
symbol Z T
symbol Pp P @D T
symbol Q P @D T
symbol x @X
symbol y @X
symbol f P @X @D
symbol G T
given both P @D P A @Pp #0 P A @Q #0 @G
given first P @Z A @Pp A @f @x
given second P @Z A @Q A @f @x
goal @G"""
    for name, body in [("same",source),("different",source.replace("@Q A @f @x","@Q A @f @y"))]:
        db = root/(name+".db")
        add(db,name,body)
        run(live,"run",db,"--grow","--distill","--steps","900")
        assert not rows(db,"select * from answers")
        assert rows(db,"select * from items where origin='suggest' and right_id is not null")
        unified = rows(db,"select * from items where origin='meet' and bundle like '%goal P @Z @G%'")
        assert bool(unified) == (name=="same")


def exclude_request(root):
    db = root/"oppose.db"
    source = """symbol X T
symbol Y T
symbol G T
symbol Bad T
given f P @X @Y
given e P @Y @Bad
given g P @X @G
goal @G"""
    q = add(db,"open",source)
    run(live,"run",db,"--steps","100","--directed")
    run(live,"oppose",db,"open","f",code=1)
    run(live,"oppose",db,"open","Bad")
    run(live,"run",db,"--steps","500")
    label, = rows(db, """select label from candidate_queries q
        join candidate_results r on r.candidate=q.id where sense='exclusion'""")[0]
    rejected, proof = root/"exclude.q", root/"exclude.proof"
    rejected.write_text(q.read_text().replace("goal @G","goal P @X @Bad"))
    run(live,"exclusion",db,"open",label,rejected,proof)
    run(checker,"check",rejected,proof)
    assert "@e" in proof.read_text() and "@f" in proof.read_text()
    assert not rows(db, "select * from answers")
    assert rows(db,"select * from candidate_paused")
    run(live,"withdraw",db,"open","unblocked","e")
    run(live,"run",db,"--steps","700")
    assert not rows(db, """select * from candidate_queries q join candidate_results r on q.id=r.candidate
        where q.owner='unblocked' and r.sense='exclusion'""")


def withdrawal(root):
    db = root/"withdraw.db"
    q = add(db,"old",atoms+"\ngiven anchor @Z\ngoal @G")
    run(live,"run",db,"--steps","500")
    verify(db,"old",q)
    run(live,"withdraw",db,"old","revised","anchor")
    run(live,"run",db,"--steps","500")
    run(live,"run",db,"--grow","--steps","900")
    assert not rows(db,"select * from answers where owner='revised'")
    assert rows(db,"""select * from items where owner='revised' and origin='repair'
        and bundle like '%goal P @Z @G%' and support not like '%anchor%'""")
    assert not rows(db, "select * from items where owner='revised' and support like '%anchor%'")


with tempfile.TemporaryDirectory(prefix="ipse-growth-") as tmp:
    exchange(Path(tmp))
    joint(Path(tmp))
    dependent(Path(tmp))
    withdrawal(Path(tmp))
    exclude_request(Path(tmp))
    synthesize(Path(tmp))
print("Open routes, sharing, method transfer, dependent gaps, withdrawal and restart passed.")
