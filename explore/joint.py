"""Budgeted choice of proven routes with one charge per shared dependency.

Identities and compatibility constraints belong to the calling verifier.
This module prices finite choices. A plan carries no proof authority.
"""
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import count


@dataclass(frozen=True)
class Unit:
    cost: int
    requires: tuple = ()


@dataclass(frozen=True)
class Route:
    name: str
    cost: int
    requires: tuple = ()
    bindings: tuple = ()


@dataclass(frozen=True)
class Plan:
    routes: tuple
    units: frozenset
    cost: int


def extend(bindings, additions):
    result = dict(bindings)
    for key, value in additions:
        if key in result and result[key] != value:
            return None
        result[key] = value
    return tuple(sorted(result.items()))


class JointSearch:
    def __init__(self, goals, units, *, paid=(), limit=10000, below=None):
        self.goals = tuple(tuple(routes) for routes in goals)
        if not self.goals or any(not routes for routes in self.goals):
            raise ValueError("each goal needs at least one route")
        if limit < 0 or (below is not None and below < 0):
            raise ValueError("negative search limit")
        self.units = dict(units)
        self.limit = limit
        self.below = below
        self.visited = 0
        self.frontier = []
        self.serial = count()
        self.closures = {}
        visiting = set()

        def close(unit):
            if unit in self.closures:
                return self.closures[unit]
            if unit in visiting:
                raise ValueError(f"cyclic dependency: {unit}")
            if unit not in self.units:
                raise ValueError(f"unknown unit: {unit}")
            definition = self.units[unit]
            if definition.cost < 0:
                raise ValueError(f"negative cost: {unit}")
            visiting.add(unit)
            result = frozenset({unit}).union(*(close(dep) for dep in definition.requires))
            visiting.remove(unit)
            self.closures[unit] = result
            return result

        for unit in self.units:
            close(unit)
        self.paid = frozenset().union(*(close(unit) for unit in paid))
        for routes in self.goals:
            if len({route.name for route in routes}) != len(routes):
                raise ValueError("duplicate route name within goal")
            for route in routes:
                if route.cost < 0 or extend((), route.bindings) is None:
                    raise ValueError(f"invalid route: {route.name}")
                for unit in route.requires:
                    close(unit)
        self.remaining = [0] * (len(self.goals) + 1)
        for i in range(len(self.goals) - 1, -1, -1):
            self.remaining[i] = self.remaining[i + 1] + min(route.cost for route in self.goals[i])
        self.enqueue((), frozenset(), (), 0)

    def enqueue(self, routes, units, bindings, cost):
        lower = cost + self.remaining[len(routes)]
        if self.below is None or lower < self.below:
            heappush(self.frontier, (lower, -len(routes), next(self.serial), routes, units, bindings, cost))

    @property
    def remaining_lower_bound(self):
        return self.frontier[0][0] if self.frontier else None

    def __iter__(self):
        while self.frontier and self.visited < self.limit:
            _, _, _, routes, units, bindings, cost = heappop(self.frontier)
            self.visited += 1
            if len(routes) == len(self.goals):
                yield Plan(routes, units, cost)
                continue
            for route in self.goals[len(routes)]:
                compatible = extend(bindings, route.bindings)
                if compatible is None:
                    continue
                additions = frozenset().union(*(self.closures[u] for u in route.requires))
                price = route.cost + sum(self.units[u].cost for u in additions - units - self.paid)
                self.enqueue(routes + (route.name,), units | additions, compatible, cost + price)
