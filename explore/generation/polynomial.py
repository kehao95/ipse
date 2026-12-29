"""Finite-dimensional pullback closure over Q. Never fit sample values."""
from collections import deque
from fractions import Fraction as Q

from .finite import names, require


class Limit(Exception):
    pass


def rat(v):
    require(type(v) in (str, int), "use integers or rational strings")
    return rat_checked(Q(v))


def add(a, b, c=1):
    out = a.copy()
    for m, v in b.items():
        new = rat_checked(out.get(m, 0) + c*v)
        if new:
            out[m] = new
        else:
            out.pop(m, None)
    return out


def rat_checked(c):
    if max(c.numerator.bit_length(), c.denominator.bit_length()) > 8192:
        raise Limit("coefficient size")
    return c


def scale(a, c):
    return {m: rat_checked(v*c) for m, v in a.items()} if c else {}


def mul(a, b, tick):
    result = {}
    for m, v in a.items():
        for n, w in b.items():
            tick()
            k = tuple(x+y for x, y in zip(m, n))
            if sum(k) > 1024:
                raise Limit("degree")
            result[k] = rat_checked(result.get(k, 0) + v*w)
    return {k: c for k, c in result.items() if c}


def unit(n):
    return {(0,)*n: Q(1)}


def parse(t, variables, tick):
    tick()
    if type(t) is not list:
        if type(t) is str and t in variables:
            return {tuple(int(s == t) for s in variables): Q(1)}
        return scale(unit(len(variables)), rat(t))
    require(len(t) == 3 and t[0] in ["+", "-", "*"], "expected binary polynomial operation")
    a = parse(t[1], variables, tick)
    b = parse(t[2], variables, tick)
    return mul(a, b, tick) if t[0] == "*" else add(a, b, 1 if t[0] == "+" else -1)


def substitute(poly, images, tick):
    out = {}
    for m, c in poly.items():
        t = scale(unit(len(images)), c)
        for power, image in zip(m, images):
            for _ in range(power):
                t = mul(t, image, tick)
        out = add(out, t)
    return out


def evaluate(poly, state):
    total = Q(0)
    for m, value in poly.items():
        for k, x in zip(m, state):
            for _ in range(k):
                value = rat_checked(value*x)
        total = rat_checked(total + value)
    return total


def unpack(q, tick):
    require(set(q) == {"kind", "variables", "initial", "updates", "goals"}, "polynomial fields")
    xs = q["variables"]
    require(names(xs) and xs and all(s.isidentifier() for s in xs), "invalid variables")
    require(type(q["initial"]) is list and len(q["initial"]) == len(xs), "wrong initial state")
    require(type(q["updates"]) is dict and names(list(q["updates"])), "updates")
    maps = {}
    for name, row in q["updates"].items():
        require(type(row) is list and len(row) == len(xs), "partial simultaneous update")
        maps[name] = [parse(t, xs, tick) for t in row]
    require(type(q["goals"]) is list and q["goals"], "empty goals")
    return [rat(x) for x in q["initial"]], maps, [parse(g, xs, tick) for g in q["goals"]]


def encode(p):
    return [[str(c), list(k)] for k, c in sorted(p.items())]


def pivot(row):
    return min(row, key=lambda k: (sum(k), k))


def reduce_row(p, basis):
    coefficients = []
    for row in basis:
        coeff = p.get(pivot(row), Q(0))
        coefficients.append(str(coeff))
        if coeff:
            p = add(p, row, -coeff)
    return p, coefficients


def discover(q, tick):
    initial, updates, goals = unpack(q, tick)
    queue = deque((j, [], g) for j, g in enumerate(goals))
    basis, origins = [], []
    while queue:
        tick()
        j, word, raw = queue.popleft()
        if evaluate(raw, initial):
            return {"violated": j, "word": word}
        row, coeffs = reduce_row(raw, basis)
        if not row:
            continue
        gain = row[pivot(row)]
        basis.append(scale(row, 1/gain))
        origins.append([j, word, coeffs + [str(gain)]])
        # Pulling a raw row preserves an actual word yielding each new need.
        for name, images in updates.items():
            queue.append((j, [name] + word, substitute(raw, images, tick)))

    def coordinates(poly):
        rem, coeffs = reduce_row(poly, basis)
        require(not rem, "closure error")
        return coeffs
    return {"basis": [encode(row) for row in basis], "origins": origins,
            "goals": [coordinates(g) for g in goals],
            "steps": {name: [coordinates(substitute(b, u, tick)) for b in basis]
                      for name, u in updates.items()}}


def combination(rows, coeffs):
    require(type(coeffs) is list and len(coeffs) == len(rows), "coefficient count")
    out = {}
    for row, c in zip(rows, coeffs):
        out = add(out, row, rat(c))
    return out


def check(q, cert, tick):
    """No pivot search, guessed basis, or finite-word testing in the positive check."""
    initial, updates, goals = unpack(q, tick)
    if "violated" in cert:
        require(set(cert) == {"violated", "word"} and type(cert["word"]) is list, "bad refutation")
        state = initial
        for op in cert["word"]:
            state = [evaluate(p, state) for p in updates[op]]
        j = cert["violated"]
        require(type(j) is int and 0 <= j < len(goals) and evaluate(goals[j], state),
                "not a counterexample")
        return
    require(set(cert) == {"basis", "origins", "goals", "steps"}, "missing identities")
    rows = []
    for encoded in cert["basis"]:
        row = {}
        for coeff, monomial in encoded:
            require(type(monomial) is list and len(monomial) == len(initial)
                    and all(type(k) is int and k >= 0 for k in monomial)
                    and sum(monomial) <= 1024, "bad monomial")
            row[tuple(monomial)] = rat(coeff)
        require(row and all(row.values()) and encoded == encode(row)
                and row[pivot(row)] == 1 and all(pivot(old) not in row for old in rows),
                "noncanonical or dependent row")
        require(not evaluate(row, initial), "basis fails at initial state")
        rows.append(row)
    require(len(cert["origins"]) == len(rows), "missing origin")
    for i, (j, word, coords) in enumerate(cert["origins"]):
        require(type(j) is int and 0 <= j < len(goals) and type(word) is list, "bad origin")
        raw = goals[j]
        for name in reversed(word):
            raw = substitute(raw, updates[name], tick)
        require(raw == combination(rows[:i+1], coords) and rat(coords[-1]), "unjustified new row")
    require(len(cert["goals"]) == len(goals), "omitted target")
    for g, coeffs in zip(goals, cert["goals"]):
        require(g == combination(rows, coeffs), "wrong readout")
    require(set(cert["steps"]) == set(updates), "missing action")
    for name, images in updates.items():
        matrix = cert["steps"][name]
        require(len(matrix) == len(rows), "missing step")
        for b, coeffs in zip(rows, matrix):
            require(substitute(b, images, tick) == combination(rows, coeffs), "not closed")
