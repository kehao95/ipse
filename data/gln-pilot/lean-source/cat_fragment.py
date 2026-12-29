"""Lower the common rewrite prefix of two existing Lean proofs to a typed equality fragment."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).parent
source = (root / "before/EndomorphismLifts.lean").read_text()
binary = Path(os.environ["IPSE_BIN"]).resolve()
run = Path(tempfile.mkdtemp(prefix="native-", dir=root))

def app(f, *args):
    for a in args:
        f = f"A {f} {a}"
    return f

def comp(a, b):
    return app("@comp", a, b)

def eq(a, b):
    return app("@Eq", a, b)

def invoke(cli, *args):
    text = subprocess.check_output([binary / cli, *args], text=True, cwd=run)
    return text

def derive(f, proof):
    a, p, c = "@a", "@p", "@c"
    start = comp(a, comp(p, f))
    current = start
    term = None
    for cmd in proof:
        if cmd == "← Category.assoc":
            assert current == start
            end = comp(comp(a, p), f)
            step = app("@symm", end, current, app("@assoc", a, p, f))
        elif cmd == "h":
            assert current == comp(comp(a, p), f)
            end = comp(comp(p, c), f)
            step = app("@whisker", comp(a, p), comp(p, c), f, "@h")
        elif cmd == "Category.assoc":
            assert current == comp(comp(p, c), f)
            end = comp(p, comp(c, f))
            step = app("@assoc", p, c, f)
        else:
            break
        term = step if term is None else app("@trans", start, current, end, term, step)
        current = end
    assert term is not None and current != start
    return eq(start, current), term

header = f"""ipse1 question
symbol M T
symbol Eq P @M P @M T
symbol comp P @M P @M @M
given assoc P @M P @M P @M {eq(comp(comp('#0','#1'),'#2'),comp('#0',comp('#1','#2')))}
given symm P @M P @M P {eq('#0','#1')} {eq('#1','#0')}
given trans P @M P @M P @M P {eq('#0','#1')} P {eq('#1','#2')} {eq('#0','#2')}
given whisker P @M P @M P @M P {eq('#0','#1')} {eq(comp('#0','#2'),comp('#1','#2'))}
given a @M
given p @M
given c @M
given h {eq(comp('@a','@p'),comp('@p','@c'))}
"""
files = []
for name in ("base", "trans"):
    text = re.search(rf"(?ms)^theorem {name}\b.*?\brw \[([^\]]+)\]", source)[1]
    goal, term = derive("@f_" + name, text.split(", "))
    q, p, b = (name + suffix for suffix in (".q", ".proof", ".bundle"))
    (run / q).write_text(header + f"given f_{name} @M\ngoal {goal}\nend\n")
    (run / p).write_text(f"ipse1 proof\nterm {term}\nend\n")
    print(invoke("ipse", "check", q, p, "--save", b).splitlines()[0])
    files += [q,b]
print(run, flush=True)
print(invoke("ipse-live", "distill", "math.ipse", "--files", *files), flush=True)
listing = invoke("ipse-live", "theory", "math.ipse")
generic = []
for line in listing.splitlines():
    header, _, term = line.partition(" term ")
    if "requires=[M Eq comp assoc symm trans whisker]" in header and term.count("@assoc") == 2:
        generic.append(header.split()[0].split("=")[1])
assert len(generic) == 1
print(invoke("ipse-live", "theory", "math.ipse", generic[0], "general"), flush=True)
for i, name in enumerate(("base", "trans"), 1):
    print(invoke("ipse", "replay", name + ".q", f"general/{i}.rebuilt.bundle").splitlines()[0])

# Recheck the inferred shared law on a fresh postcomposition, taken from the
# third existing theorem. Its other steps stay with Lean.
goal, _ = derive("@d", ["← Category.assoc", "h", "Category.assoc"])
holdout = (run / "base.q").read_text().split("given f_base", 1)[0]
(run / "comp.q").write_text(holdout + f"given d @M\ngoal {goal}\nend\n")
specialized = []
for line in listing.splitlines():
    header, _, term = line.partition(" term ")
    if "requires=[M Eq comp assoc symm trans whisker a p c h]" in header and term.count("@assoc") == 2:
        specialized.append(header.split()[0].split("=")[1])
assert len(specialized) == 1
invoke("ipse-live", "add", "math.ipse", "comp", "comp.q", "--defer", "assoc,symm,trans,whisker")
invoke("ipse-live", "use", "math.ipse", specialized[0], "comp")
print(invoke("ipse-live", "run", "math.ipse", "--steps", "800", "--until", "comp"), flush=True)
print(invoke("ipse-live", "proof", "math.ipse", "comp", "comp.q", "comp.proof"), flush=True)

def read_expr(tokens):
    name = next(tokens)
    if name == "A":
        return ("A", read_expr(tokens), read_expr(tokens))
    if name == "L":
        return ("L", read_expr(tokens), read_expr(tokens))
    return name

def to_lean(expr):
    args = []
    while isinstance(expr, tuple) and expr[0] == "A":
        _, expr, arg = expr
        args.insert(0, arg)
    if not args:
        return {"#0": "a", "#1": "π", "#2": "f", "#3": "c", "#4": "h"}[expr]
    if expr == "@trans" and len(args) == 5:
        return f"(Eq.trans {to_lean(args[3])} {to_lean(args[4])})"
    if expr == "@symm" and len(args) == 3:
        return f"(Eq.symm {to_lean(args[2])})"
    if expr == "@whisker" and len(args) == 4:
        return f"(congrArg (· ≫ {to_lean(args[2])}) {to_lean(args[3])})"
    if expr == "@assoc" and len(args) == 3:
        return "(Category.assoc " + " ".join(map(to_lean, args)) + ")"
    raise ValueError((expr, args))

line = re.search(r"(?m)^term (.+)$", (run / "general/law.bundle").read_text())[1]
tree = read_expr(iter(line.split()))
for _ in range(5):
    assert tree[0] == "L"
    tree = tree[2]
lean_expression = to_lean(tree)
print("Lean body:", lean_expression)
path = root / "after/EndomorphismLifts.lean"
s = path.read_text()
s = re.sub(r"(?ms)(^private theorem lift_postcompose .*? :=\n).*?(?=\n\ntheorem comp )",
           lambda m: m[1] + "  " + lean_expression, s, count=1)
path.write_text(s)
