"""Check joint selection against exhaustive enumeration of a finite table."""
from itertools import product
import random

from joint import JointSearch, Route, Unit


def first(goals, units, **options):
    return next(iter(JointSearch(goals, units, **options)))


choices = [(Route("direct", 5), Route("shared", 1, ("lemma",)))] * 3
units = {"lemma": Unit(9)}
assert first(choices[:1], units).routes == ("direct",)
assert first(choices[:2], units).routes == ("direct",) * 2
assert first(choices, units).routes == ("shared",) * 3
assert first(choices, units).cost == 12
assert first(choices, units, paid=("lemma",)).cost == 3

same_base = [(Route("direct", 1, ("original-base",)), Route("shared", 1, ("lemma",)))] * 3
assert first(same_base, {**units, "original-base": Unit(4)}).cost == 7
assert not list(JointSearch(choices, units, below=12))
stopped = JointSearch(choices, units, limit=1)
assert not list(stopped)
assert stopped.remaining_lower_bound is not None

rng = random.Random(22)
for _ in range(40):
    priced = {"A": Unit(rng.randrange(6)), "B": Unit(rng.randrange(6), ("A",))}
    goals = [
        [Route("direct", rng.randrange(6)),
         Route("shared", rng.randrange(6), (rng.choice(("A", "B")),), (("slot", rng.randrange(2)),))]
        for _ in range(4)
    ]
    costs = []
    for combo in product(*goals):
        if len({value for route in combo for _, value in route.bindings}) > 1:
            continue
        refs = {dep for route in combo for dep in route.requires}
        if "B" in refs:
            refs.add("A")
        costs.append(sum(route.cost for route in combo) + sum(priced[u].cost for u in refs))
    assert [plan.cost for plan in JointSearch(goals, priced)] == sorted(costs)

try:
    JointSearch(choices, {"lemma": Unit(1, ("lemma",))})
except ValueError:
    pass
else:
    raise AssertionError("accepted a cyclic dependency")
print("Joint selection agrees with the exhaustive controls")
