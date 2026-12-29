"""Bounded L2 proposals and independent, problem-relative certificate checks."""
import json

from . import finite, pattern, polynomial
from .finite import require
from .polynomial import Limit


def encode(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":"))


def load(text):
    def unique(fields):
        d = dict(fields)
        require(len(fields) == len(d), "duplicate field")
        return d

    def reject(_):
        raise ValueError("expected exact integers or rational strings")
    return json.loads(text, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)


def meter(limit):
    def tick():
        nonlocal limit
        if limit <= 0:
            raise Limit("work")
        limit -= 1
    return tick


def discover(q, limit=100000):
    q = load(encode(q))
    tick = meter(limit)
    kind = q["kind"]
    if kind == "polynomial":
        return polynomial.discover(q, tick)
    if kind == "conflicts":
        return finite.conflicts(q, tick)
    if kind == "pattern":
        return pattern.discover(q, tick)
    require(kind in ("path", "reach", "separate"), "unknown task")
    finite.validate(q)
    return {"reach": finite.reach, "path": finite.path, "separate": finite.separate}[kind](q, tick)


def check(q, cert, limit=1000000):
    kind = q["kind"]
    if kind == "polynomial":
        polynomial.check(q, cert, meter(limit))
        return "refuted" if "violated" in cert else "inductive"
    if kind == "conflicts":
        finite.check_conflicts(q, cert, meter(limit))
        return "sufficient" if cert["options"] else "excluded"
    if kind == "pattern":
        pattern.check(q, cert)
        return "instances-only"
    require(kind in ("path", "reach", "separate"), "unknown task")
    finite.validate(q)
    if kind == "path":
        return finite.check_path(q, cert)
    if kind == "reach":
        finite.check_reach(q, cert, meter(limit))
        return "reachable" if all(r["reachable"] for r in cert["goals"].values()) else "blocked"
    finite.check_separate(q, cert)
    return "excluded" if "excluded" in cert else "constructed"


def records(q, cert):
    """One slice per supported result. References always name earlier exports.
    Structural edges are hypotheses to network. check() gives them meaning.
    """
    kind = q["kind"]
    if kind == "polynomial" and "basis" in cert:
        for i, origin in enumerate(cert["origins"]):
            yield ["generated", i, origin[:2]], [j for j, c in enumerate(origin[2][:-1])
                                                if polynomial.rat(c)]
        yield ["induction", len(cert["basis"])], list(range(len(cert["basis"])))
        for i in range(len(q["goals"])):
            yield ["recover", i], [len(cert["basis"])]
    elif kind == "polynomial":
        yield ["violated", cert["violated"], cert["word"]], []
    elif kind == "path" and "closed" in cert:
        yield ["barrier", cert["closed"]], []
    elif kind == "path" or kind == "reach":
        for i, parents in cert["log"]:
            yield ["support", i, q["rules"][i]], parents
        if kind == "path":
            yield ["delivery", q["goals"]], cert["roots"]
            return
        for x in q["goals"]:
            yield ["conditions", x, cert["goals"][x]], cert["frontier"][x]
    elif kind == "conflicts":
        table, _ = finite.conflict_table(q)
        yield from records(table, cert["support"])
        yield ["conflicts", cert["clauses"]], [len(cert["support"]["log"])]
        yield ["options", cert["options"]], [len(cert["support"]["log"])+1]
    elif kind == "pattern":
        yield ["template", cert["template"]], []
        for i in range(len(q["uses"])):
            yield ["instance", i], [0]
    else:
        for i, (cause, remedy) in enumerate(cert["rounds"]):
            yield ["conflict", cause], [] if not i else [2*i-1]
            yield ["refinement", remedy], [2*i]
        n = len(cert["rounds"])
        yield (["excluded"] if "excluded" in cert else ["judgment", cert["witness"]]), (
            [] if not n else [2*n-1])


def snapshot(q, cert):
    rows = ["ipse1 network"]
    outputs = []
    for i, (label, refs) in enumerate(records(q, cert)):
        ids = " ".join(map(str, range(len(refs) + 1)))
        entry = encode(label)
        rows += [f'slice {len(refs)+1} "generation.{i}"', "node " + entry]
        rows.extend("node " + outputs[j] for j in refs)
        rows.append(f"edge 0 {len(refs)}" + "".join(f" {j+1}" for j in range(len(refs))) +
                    ' - "combine"')
        rows.extend(f'edge {j+1} 0 {r}/0 "use"' for j, r in enumerate(refs))
        rows += ["tree " + ids, "export 0 " + entry, "end"]
        outputs.append(entry)
    rows.append("data generation " + encode([q, cert]))
    return "\n".join(rows) + "\n"


def replay(q, text):
    _, sep, payload = text.rpartition("\ndata generation ")
    require(sep, "missing generation evidence")
    problem, cert = load(payload)
    require(encode(problem) == encode(q), "changed question or premises")
    status = check(q, cert)
    require(snapshot(q, cert) == text, "altered edges or payload")
    return status, cert


def slice_question(text, name):
    """Turn unproved leaves into *hypothetical* premises, never into offers."""
    require(text.startswith("ipse1 network\n"), "unknown network")
    matches = []
    for part in text.split("\nslice ")[1:]:
        head, *lines = part.split("\nend\n", 1)[0].splitlines()
        n, title = head.split(" ", 1)
        if load(title) != name:
            continue
        xs = [f"J{i}" for i in range(int(n))]
        rules = []
        for row in lines:
            if row.startswith("edge "):
                _, i, k, tail = row.split(" ", 3)
                inputs = tail.split(maxsplit=int(k))[:int(k)]
                ids = [int(j) for j in [i] + inputs]
                require(all(0 <= j < len(xs) for j in ids), "unbound node")
                rules.append([[xs[j] for j in ids[1:]], xs[ids[0]], None])
        heads = {r[1] for r in rules}
        rules += [[[], x, x] for x in xs if x not in heads]
        matches.append(dict(kind="reach", states=xs, goals=["J0"], rules=rules, active=[]))
    require(len(matches) == 1, "missing or ambiguous slice")
    return matches[0]
