"""Finite positive implications. A merge is a local hypothesis, never a fact."""
from collections import deque
from itertools import product


def require(test, message):
    if not test:
        raise ValueError(message)


def names(xs):
    return (type(xs) is list and all(isinstance(x, str) and x for x in xs)
            and len(set(xs)) == len(xs))


def validate(q):
    reach = q["kind"] in ("path", "reach")
    expected = {"kind", "states", "rules", "active"}
    expected |= {"goals"} if reach else {"reads", "actions"}
    require(set(q) == expected, "unexpected problem fields")
    xs = q["states"]
    require(names(xs) and xs and names(q["active"]), "bad alphabet")
    require(type(q["rules"]) is list, "expected ordered rules")
    switches = set()
    for rule in q["rules"]:
        require(type(rule) is list and len(rule) == 3, "expected [inputs, head, switch]")
        inputs, head, key = rule
        require(type(inputs) is list and all(x in xs for x in inputs)
                and (head in xs or (not reach and head is None)), "unknown position")
        if key is not None:
            require(type(key) is str and key, "invalid premise")
            switches.add(key)
    require(set(q["active"]) <= switches, "unknown active premise")
    if reach:
        require(names(q["goals"]) and q["goals"] and set(q["goals"]) <= set(xs), "bad goals")
    else:
        for name in ["reads", "actions"]:
            table = q[name]
            require(type(table) is dict and names(list(table)), "bad operation names")
            for col in table.values():
                require(type(col) is list and len(col) == len(xs), "partial operation")
                require(all(x in xs for x in col) if name == "actions" else
                        all(type(x) in (int, str) for x in col), "bad observation")


def minimal(sets):
    result = []
    for v in sorted(set(sets), key=lambda s: (len(s), sorted(s))):
        if not any(w <= v for w in result):
            result.append(v)
    return result


def answers(q, family):
    active = set(q["active"])
    result = {}
    for g in q["goals"]:
        missing = minimal(k.difference(active) for k in family[g])
        result[g] = {"reachable": bool(missing and not missing[0]),
                     "repairs": [sorted(k) for k in missing]}
    return result


def reach(q, tick):
    # Keep every witness in the log, including those later superseded.
    log = []
    labels = {x: {} for x in q["states"]}
    changed = True
    while changed:
        changed = False
        for i, (args, head, key) in enumerate(q["rules"]):
            for parents in product(*(list(labels[a].items()) for a in args)):
                tick()
                need = frozenset(() if key is None else [key]).union(*(p[0] for p in parents))
                current = labels[head]
                if any(s <= need for s in current):
                    continue
                for s in list(current):
                    if need < s:
                        del current[s]
                current[need] = len(log)
                log.append([i, [p[1] for p in parents]])
                changed = True
    return dict(log=log, frontier={x: list(row.values()) for x, row in labels.items()},
                goals=answers(q, labels))


def derivations(q, log):
    proofs = []
    for i, refs in log:
        require(type(i) is int and 0 <= i < len(q["rules"]), "unknown rule")
        args, head, key = q["rules"][i]
        require(all(type(j) is int and 0 <= j < len(proofs) for j in refs), "ungrounded")
        require(args == [proofs[j][0] for j in refs], "wrong arguments or order")
        need = frozenset(() if key is None else [key]).union(*(proofs[j][1] for j in refs))
        proofs.append((head, need))
    return proofs


def path(q, tick):
    """Stop at the first simultaneous delivery. No supports of unused rules required."""
    log, ids = [], {}
    todo = set(q["goals"])
    while True:
        size = len(ids)
        for i, (args, head, key) in enumerate(q["rules"]):
            tick()
            if head in ids or (key is not None and key not in q["active"]):
                continue
            if all(x in ids for x in args):
                ids[head] = len(log)
                log.append([i, [ids[x] for x in args]])
                todo.discard(head)
                if not todo:
                    return {"log": log, "roots": [ids[x] for x in q["goals"]]}
        if len(ids) == size:
            return {"closed": sorted(ids)}


def check_path(q, cert):
    if "closed" in cert:
        xs = cert["closed"]
        require(set(cert) == {"closed"} and names(xs) and set(xs) <= set(q["states"])
                and not set(q["goals"]) <= set(xs), "not a barrier")
        for args, head, key in q["rules"]:
            if key is None or key in q["active"]:
                require(not set(args) <= set(xs) or head in xs, "not closed")
        return "blocked"
    require(set(cert) == {"log", "roots"}, "wrong delivery")
    proofs = derivations(q, cert["log"])
    require(all(deps.issubset(q["active"]) for _, deps in proofs), "withdrawn premise")
    require(all(type(j) is int and 0 <= j < len(proofs) for j in cert["roots"]) and
            q["goals"] == [proofs[j][0] for j in cert["roots"]], "wrong root")
    return "reachable"


def check_reach(q, cert, tick):
    """Two inclusions: reconstruct finite trees and check a closed upper bound."""
    require(set(cert) == {"log", "frontier", "goals"}, "wrong reach certificate")
    proofs = derivations(q, cert["log"])
    require(set(cert["frontier"]) == set(q["states"]), "missing position")
    labels = {}
    for x, ids in cert["frontier"].items():
        require(all(type(j) is int and 0 <= j < len(proofs) and proofs[j][0] == x
                    for j in ids), "wrong proof")
        row = [proofs[j][1] for j in ids]
        require(len(minimal(row)) == len(row), "redundant supports")
        labels[x] = row
    for args, head, key in q["rules"]:
        for given in product(*(labels[a] for a in args)):
            tick()
            need = set().union(*given)
            if key is not None:
                need.add(key)
            require(any(s <= need for s in labels[head]), "missing derivation")
    require(answers(q, labels) == cert["goals"] and
            all(type(row["reachable"]) is bool for row in cert["goals"].values()),
            "incorrect residuals")


def tables(q):
    xs = q["states"]
    return ({n: dict(zip(xs, col)) for n, col in q["reads"].items()},
            {n: dict(zip(xs, col)) for n, col in q["actions"].items()})


def saturate(q, columns, tick):
    groups = {}
    for x in q["states"]:
        groups.setdefault(tuple(c[x] for c in columns), []).append(x)
    known = set()
    trace = []
    while True:
        old = len(known)
        for i, (args, head, key) in enumerate(q["rules"]):
            tick()
            if head not in known and (key is None or key in q["active"]) and known.issuperset(args):
                trace.append(i)
                known.add(head)
                if head is None:
                    return None, trace
        for xs in groups.values():
            src = next((x for x in xs if x in known), None)
            if src is not None:
                for x in xs:
                    if x not in known:
                        trace.append([src, x])
                        known.add(x)
        if len(known) == old:
            return sorted(known), trace


def conflict(q, trace):
    """Slice backwards from ⊥. Only merges and real switches in that proof count."""
    need, pairs, guard, chosen = {None}, [], set(), []
    for step in reversed(trace):
        if type(step) is list:
            x, y = step
            if y not in need:
                continue
            pairs.append(step)
            need.add(x)
        else:
            args, head, key = q["rules"][step]
            if head not in need:
                continue
            need.update(args)
            if key is not None:
                guard.add(key)
        chosen.append(step)
    return {"steps": chosen[::-1], "when": sorted(guard), "split": pairs[::-1]}


def distinguish(pairs, reads, actions, tick):
    todo = deque((tuple(pair), []) for pair in pairs)
    seen = set()
    while todo:
        (x, y), word = todo.popleft()
        if (x, y) in seen:
            continue
        tick()
        seen.add((x, y))
        for name, read in reads.items():
            if read[x] != read[y]:
                return {"word": word, "read": name}
        for name, step in actions.items():
            todo.append(((step[x], step[y]), word + [name]))
    return {"closed": [list(row) for row in sorted(seen)]}


def observe(xs, proof, reads, actions):
    require(set(proof) == {"word", "read"} and type(proof["word"]) is list, "bad observation")
    states = {x: x for x in xs}
    for op in proof["word"]:
        states = {x: actions[op][v] for x, v in states.items()}
    return {x: reads[proof["read"]][v] for x, v in states.items()}


def separate(q, tick):
    reads, actions = tables(q)
    columns, rounds = list(reads.values()), []
    while True:
        solution, trace = saturate(q, columns, tick)
        if solution is not None:
            return dict(rounds=rounds, witness=solution, proof=trace)
        cause = conflict(q, trace)
        remedy = distinguish(cause["split"], reads, actions, tick)
        rounds.append([cause, remedy])
        if "closed" in remedy:
            return dict(rounds=rounds, excluded=True)
        columns.append(observe(q["states"], remedy, reads, actions))


def check_separate(q, cert):
    reads, actions = tables(q)
    columns = list(reads.values())

    def same(x, y):
        return all(c[x] == c[y] for c in columns)

    def replay(steps):
        known = set()
        for entry in steps:
            require(None not in known, "steps after conflict")
            if type(entry) is int:
                require(0 <= entry < len(q["rules"]), "unknown rule")
                args, head, key = q["rules"][entry]
                require(known.issuperset(args) and (key is None or key in q["active"]),
                        "wrong premise")
            else:
                require(type(entry) is list and len(entry) == 2, "expected merge")
                x, head = entry
                require(x in known and head in q["states"] and same(x, head), "illegal merge")
            require(head not in known, "repeat")
            known.add(head)
        return known

    for i, (cause, remedy) in enumerate(cert["rounds"]):
        steps = cause["steps"]
        require(None in replay(steps) and cause == conflict(q, steps), "wrong obstruction")
        if "closed" in remedy:
            require(set(remedy) == {"closed"} and i + 1 == len(cert["rounds"])
                    and set(cert) == {"rounds", "excluded"} and cert["excluded"] is True,
                    "bad exclusion")
            relation = {tuple(row) for row in remedy["closed"]}
            require(all(tuple(p) in relation for p in cause["split"]), "incomplete obstruction")
            for x, y in relation:
                require(x in q["states"] and y in q["states"] and same(x, y), "separated")
                require(all((a[x], a[y]) in relation for a in actions.values()), "not closed")
            return
        col = observe(q["states"], remedy, reads, actions)
        require(any(col[x] != col[y] for x, y in cause["split"]), "irrelevant observation")
        columns.append(col)
    require(set(cert) == {"rounds", "witness", "proof"}, "missing witness")
    model = replay(cert["proof"])
    require(None not in model and sorted(model) == cert["witness"], "unrooted witness")
    for x in model:
        require(all(y in model or not same(x, y) for y in q["states"]), "not representable")
    for args, head, key in q["rules"]:
        if key is None or key in q["active"]:
            require(not model.issuperset(args) or head in model, "unsatisfied obligation")


def conflict_table(q):
    """Reduce simultaneous true and hypothetical merge switches to one positive table."""
    base = dict(q)
    offers = base.pop("offers")
    require("actions" not in q, "use separate for generated observations")
    validate(dict(base, actions={}))
    validate(dict(kind="separate", states=q["states"], active=[], rules=[],
                  actions={}, reads=offers))
    xs = q["states"]
    bottom = next(v for v in ("!"*i for i in range(1, len(xs)+2)) if v not in xs)
    # Use disjoint switch spaces, even if a user gives a switch a numeric name.
    rules = [[args, head if head is not None else bottom, "p"+key if key else None]
             for args, head, key in q["rules"]]
    pairs = {}
    for i, x in enumerate(xs):
        for j in range(i+1, len(xs)):
            if any(col[i] != col[j] for col in q["reads"].values()):
                continue
            name = "m"+str(len(pairs))
            pairs[name] = (i, j)
            rules += [[[x], xs[j], name], [[xs[j]], x, name]]
    return dict(kind="reach", states=xs+[bottom], goals=[bottom], active=[], rules=rules), pairs


def obstructions(q, table, pairs, cert):
    bottom, = table["goals"]
    clauses, obligations = [], []
    for support in cert["goals"][bottom]["repairs"]:
        when = [s[1:] for s in support if s.startswith("p")]
        merged = [pairs[s] for s in support if s in pairs]
        clauses.append({"when": when, "split": [[q["states"][i], q["states"][j]]
                                              for i, j in merged]})
        if set(when).issubset(q["active"]):
            obligations.append(frozenset(name for name, col in q["offers"].items()
                                         if any(col[i] != col[j] for i, j in merged)))
    return clauses, minimal(obligations)


def conflicts(q, tick):
    table, pairs = conflict_table(q)
    cert = reach(table, tick)
    clauses, requirements = obstructions(q, table, pairs, cert)
    options = [frozenset()]
    for choices in requirements:
        following = []
        for option in options:
            for name in sorted(choices):
                tick()
                following.append(option | {name})
        options = minimal(following)
    return {"support": cert, "clauses": clauses, "options": [sorted(o) for o in options]}


def check_conflicts(q, cert, tick):
    require(set(cert) == {"support", "clauses", "options"}, "conflict fields")
    table, pairs = conflict_table(q)
    check_reach(table, cert["support"], tick)
    clauses, requirements = obstructions(q, table, pairs, cert["support"])
    require(cert["clauses"] == clauses, "changed guard or merge")
    options = cert["options"]
    require(type(options) is list and all(names(o) and set(o) <= set(q["offers"]) for o in options),
            "unknown observation")
    sets = [frozenset(o) for o in options]
    require(len(minimal(sets)) == len(sets), "redundant option")
    require(all(o & c for o in sets for c in requirements), "unresolved conflict")
    # A solution containing no listed option must miss one member of each.
    # Even keeping all other observations must then fail some requirement.
    for omitted in product(*[sorted(o) for o in sets]):
        tick()
        require(any(c.issubset(omitted) for c in requirements), "incomplete options")
