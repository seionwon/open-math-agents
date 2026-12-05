"""Exact single-state generalized PageRank elimination, with independent checks.

The view shares its input. Vertex sets are carried by the caller, so constructing
a view never scans unaffected vertices. Dictionary access has expected O(1) cost.
Run with Python 3.10+ to reproduce all exact-rational tests.
"""
from fractions import Fraction as F
from itertools import permutations
from random import Random


class SparseModel:
    def __init__(self, rows, law):
        self.rows = rows
        self.law_entries = law
        self.columns = {i: {} for i in rows}
        self.missing = {}
        for i, row in rows.items():
            self.missing[i] = 1 - sum(row.values())
            assert self.missing[i] >= 0
            for j, weight in row.items():
                assert weight > 0
                self.columns[j][i] = weight
        assert set(law) <= set(rows) and sum(law.values()) == 1 and min(law.values()) >= 0

    def link(self, i, j):
        return self.rows[i].get(j, F(0))

    def law(self, j):
        return self.law_entries.get(j, F(0))

    def reset(self, i):
        return self.missing[i]

    def entry(self, i, j):
        return self.link(i, j) + self.reset(i) * self.law(j)


class Elimination:
    """Retain Q, b, and P by reference. Only the removed row and column are copied."""

    def __init__(self, old, v, fallback=None):
        self.old, self.v = old, v
        self.enter = old.columns[v].copy()
        self.leave = old.rows[v].copy()
        self.enter.pop(v, None)
        self.leave.pop(v, None)
        self.d = 1 - old.link(v, v)
        self.e = 1 - old.entry(v, v)
        self.bv, self.pv = old.reset(v), old.law(v)
        if self.e == 0 and self.pv == 1 and (fallback is None or fallback == v):
            raise ValueError("Supply one retained vertex for the absorbing fallback.")
        self.fallback = fallback

    def link(self, i, j):
        direct = self.old.link(i, j)
        if self.e == 0:
            return direct
        return direct + self.enter.get(i, F(0)) * self.leave.get(j, F(0)) / self.d

    def reset(self, i):
        incoming = self.enter.get(i, F(0))
        if self.e == 0:
            return self.old.reset(i) + incoming
        return self.old.reset(i) + incoming * self.bv / self.d

    def law(self, j):
        if self.e == 0:
            return self.old.law(j) / (1 - self.pv) if self.pv < 1 else F(j == self.fallback)
        return (self.d * self.old.law(j) + self.pv * self.leave.get(j, F(0))) / self.e

    def entry(self, i, j):
        return self.link(i, j) + self.reset(i) * self.law(j)

    def materialize(self, retained):
        rows = {i: {j: w for j in retained if (w := self.link(i, j))} for i in retained}
        return SparseModel(rows, {j: self.law(j) for j in retained})


def solve(a, b):
    """Independent rational Gauss-Jordan solver, used only for verification."""
    n = len(b)
    t = [list(map(F, row)) + [F(y)] for row, y in zip(a, b)]
    for i in range(n):
        pivot = next(k for k in range(i, n) if t[k][i])
        t[i], t[pivot] = t[pivot], t[i]
        scale = t[i][i]
        t[i] = [x / scale for x in t[i]]
        for k in range(n):
            if k != i and t[k][i]:
                scale = t[k][i]
                t[k] = [x - scale * y for x, y in zip(t[k], t[i])]
    return [row[-1] for row in t]


def stationary(model, states):
    a = [[model.entry(i, j) - (i == j) for i in states] for j in states[:-1]]
    p = solve(a + [[1] * len(states)], [0] * (len(states) - 1) + [1])
    assert min(p) >= 0
    return dict(zip(states, p))


def dirichlet_trace(model, keep, drop):
    """Compute hitting probabilities independently, using the original full M."""
    killed = [[F(i == j) - model.entry(i, j) for j in drop] for i in drop]
    result = {}
    for j in keep:
        exits = solve(killed, [model.entry(i, j) for i in drop])
        for i in keep:
            result[i, j] = model.entry(i, j) + sum(model.entry(i, k) * x for k, x in zip(drop, exits))
    return result


def block_factors(model, keep, drop):
    """Direct block formula using Q alone, with one shared restart distribution."""
    killed = [[F(i == j) - model.link(i, j) for j in drop] for i in drop]
    escape = solve(killed, [model.reset(i) for i in drop])
    normalizer = 1 - sum(model.law(k) * x for k, x in zip(drop, escape))
    new_reset = {i: model.reset(i) + sum(model.link(i, k) * x for k, x in zip(drop, escape)) for i in keep}
    rows, law = {i: {} for i in keep}, {}
    for j in keep:
        exits = solve(killed, [model.link(i, j) for i in drop])
        law[j] = (model.law(j) + sum(model.law(k) * x for k, x in zip(drop, exits))) / normalizer
        for i in keep:
            w = model.link(i, j) + sum(model.link(i, k) * x for k, x in zip(drop, exits))
            if w:
                rows[i][j] = w
    result = SparseModel(rows, law)
    assert all(result.reset(i) == new_reset[i] for i in keep)
    return result


def random_model(rng, states):
    # A positive restart probability and full-support law ensure irreducibility.
    law = {j: F(rng.randrange(1, 8)) for j in states}
    total = sum(law.values())
    law = {j: x / total for j, x in law.items()}
    rows = {}
    for i in states:
        raw = {j: F(rng.randrange(8)) for j in states if rng.random() < 0.45}
        denominator = sum(raw.values()) + rng.randrange(1, 8)
        rows[i] = {j: x / denominator for j, x in raw.items() if x}
    return SparseModel(rows, law)


def checks():
    rng = Random(394189)
    examples = orders = 0
    for n in range(4, 9):
        states = list(range(n))
        for _ in range(20):
            old = random_model(rng, states)
            v = rng.choice(states)
            one = Elimination(old, v)
            rest = [i for i in states if i != v]
            p = stationary(old, states)
            u = stationary(one, rest)
            implied_mass = sum(u[i] * old.entry(i, v) for i in rest) / one.e
            assert implied_mass / (1 + implied_mass) == p[v]
            assert all(u[i] == p[i] / (1 - p[v]) for i in rest)
            drop = rng.sample(states, 3)
            keep = [i for i in states if i not in drop]
            exact = dirichlet_trace(old, keep, drop)
            block = block_factors(old, keep, drop)
            for order in permutations(drop):
                m = old
                live = states.copy()
                for v in order:
                    live.remove(v)
                    m = Elimination(m, v).materialize(live)
                for j in keep:
                    assert m.law(j) == block.law(j)
                    for i in keep:
                        assert m.link(i, j) == block.link(i, j)
                        assert m.entry(i, j) == exact[i, j]
                orders += 1
            examples += 1
    # Mixed recurrent classes and an absorbing vertex. Positive stationary mass
    # away from v is supported at 1; transient state 2 may feed v.
    for pv in (F(0), F(2, 5), F(1)):
        old = SparseModel({0: {0: F(1)}, 1: {1: F(1)}, 2: {0: F(1, 3)}}, {0: pv, 1: 1 - pv})
        reduced = Elimination(old, 0, fallback=2).materialize([1, 2])
        assert reduced.entry(1, 1) == 1
        assert all(sum(reduced.entry(i, j) for j in (1, 2)) == 1 for i in (1, 2))
    # Genuine fill even if the original chain is irreducible.
    k, ell = 17, 23
    a, b = range(k), range(k, k + ell)
    v, z, t = k + ell, k + ell + 1, k + ell + 2
    rows = {i: {v: F(1)} for i in a}
    rows.update({j: {z: F(1)} for j in b})
    rows.update({v: {j: F(1, ell) for j in b}, z: {}, t: {i: F(1, k) for i in a}})
    view = Elimination(SparseModel(rows, {t: F(1)}), v)
    assert view.entry(z, t) == 1 and all(view.entry(i, t) == 0 for i in a)
    assert all(view.link(i, j) == F(1, ell) for i in a for j in b)
    print(f"{examples} stationary lifts, {orders} block/order comparisons, 3 absorbing cases, {k * ell} forced links")


if __name__ == "__main__":
    checks()
