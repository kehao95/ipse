"""Typed anti-unification on free first-order terms. No universal proof inferred."""
from .finite import require, names


def validate(q):
    require(set(q) == {"kind", "signature", "uses"}, "pattern fields")
    sig = q["signature"]
    require(type(sig) is dict and names(list(sig)), "bad signature")
    for ty in sig.values():
        require(type(ty) is list and ty and all(type(t) is str and t for t in ty), "bad sorts")

    def sort(t):
        require(type(t) is list and t and type(t[0]) is str, "expected constructor")
        ty = sig[t[0]]
        require([sort(c) for c in t[1:]] == ty[:-1], "ill-sorted application")
        return ty[-1]

    require(type(q["uses"]) is list and len(q["uses"]) >= 2, "need two uses")
    require(len({sort(t) for t in q["uses"]}) == 1, "incompatible uses")


def discover(q, tick):
    validate(q)
    slots = []

    def visit(column):
        tick()
        op = column[0][0]
        if all(t[0] == op for t in column):
            return [op] + [visit([t[i] for t in column]) for i in range(1, len(column[0]))]
        if column not in slots:
            slots.append(column)
        return slots.index(column)

    tree = visit(q["uses"])
    return {"template": tree, "columns": slots}


def check(q, cert):
    validate(q)
    require(set(cert) == {"template", "columns"}, "pattern fields")
    slots = cert["columns"]
    used = []

    def recover(p):
        if type(p) is int:
            require(0 <= p < len(slots), "invalid slot")
            if p not in used:
                used.append(p)
            col = slots[p]
            require(type(col) is list and len(col) == len(q["uses"]) and
                    len({t[0] for t in col}) > 1, "dropped common constructor or wrong arity")
            return col
        require(type(p) is list and p and type(p[0]) is str, "bad template")
        children = [recover(child) for child in p[1:]]
        return [[p[0]] + [c[i] for c in children] for i in range(len(q["uses"]))]

    require(recover(cert["template"]) == q["uses"], "broken instance")
    require(used == list(range(len(slots))) and all(slots.index(c) == i
            for i, c in enumerate(slots)), "lost sharing")
