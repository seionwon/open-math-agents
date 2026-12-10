"""Independently recover unweighted octic trace fibers from PGL2 fixed spaces.

The identity term is the independently enumerated normalized-model distribution
in the census CSV. Nonidentity terms are computed from conjugacy classes and
linear eigenspaces, without using branch-orbit representatives or stabilizers.
"""

import argparse
import csv
from collections import Counter
from itertools import product
from pathlib import Path


def canonical(a, p):
    inv = pow(next(x for x in a if x), -1, p)
    return tuple(x * inv % p for x in a)


def mul(a, b, p):
    u, v, w, z = a
    i, j, k, l = b
    return (
        (u * i + v * k) % p,
        (u * j + v * l) % p,
        (w * i + z * k) % p,
        (w * j + z * l) % p,
    )


def conjugacy(p):
    group = {
        canonical(m, p)
        for m in product(range(p), repeat=4)
        if (m[0] * m[3] - m[1] * m[2]) % p
    }
    left = set(group)
    while left:
        g = min(left)
        cl = {
            canonical(mul(mul(h, g, p), (h[3], -h[1], -h[2], h[0]), p), p)
            for h in group
        }
        assert cl <= left
        left -= cl
        yield g, len(cl)


def action(g, p):
    a, b, c, d = g
    cols = []
    for j in range(9):
        v = [1]
        for x, z in [(a, b)] * j + [(c, d)] * (8 - j):
            v = [
                ((v[i] * z if i < len(v) else 0) + (v[i - 1] * x if i else 0)) % p
                for i in range(len(v) + 1)
            ]
        cols.append(v)
    return list(zip(*cols))


def nullspace(m, p):
    a = [list(r) for r in m]
    order = []
    n = len(a[0])
    for c in range(n):
        r = len(order)
        j = next((j for j in range(r, len(a)) if a[j][c] % p), None)
        if j is None:
            continue
        a[j], a[r] = a[r], a[j]
        v = pow(a[r][c], -1, p)
        a[r] = [x * v % p for x in a[r]]
        for j in range(len(a)):
            if j != r and a[j][c]:
                z = a[j][c]
                a[j] = [(x - z * y) % p for x, y in zip(a[j], a[r])]
        order.append(c)
    for free in range(n):
        if free in order:
            continue
        v = [0] * n
        v[free] = 1
        for j, k in enumerate(order):
            v[k] = -a[j][free] % p
        yield v


def lines(basis, p):
    for j, b in enumerate(basis):
        tail = basis[j + 1 :]
        for coords in product(range(p), repeat=len(tail)):
            yield [
                (v + sum(z * u[i] for z, u in zip(coords, tail))) % p
                for i, v in enumerate(b)
            ]


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def trace(f, p, chi):
    a = trim(f[:])
    if len(a) < 8:
        return None
    b = trim([i * a[i] % p for i in range(1, len(a))])
    while len(b) > 1:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            off = len(a) - len(b)
            z = a[-1] * inv % p
            for i, c in enumerate(b):
                a[i + off] = (a[i + off] - z * c) % p
            trim(a)
        a, b = b, a
    if not b:
        return None

    def ev(x):
        z = 0
        for c in reversed(f):
            z = (z * x + c) % p
        return z

    return -chi[f[8]] - sum(chi[ev(x)] for x in range(p))


def verify(path):
    with path.open() as f:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
    p = rows[0]["field"]
    target = {r["trace"]: r["classes"] for r in rows}
    totals = Counter({r["trace"]: r["normalized_models"] for r in rows})
    squares = {i * i % p for i in range(1, p)}
    chi = [0] + [1 if i in squares else -1 for i in range(1, p)]
    size = 0
    classes = 0
    for g, mult in conjugacy(p):
        size += mult
        classes += 1
        if g == (1, 0, 0, 1):
            assert mult == 1
            continue
        mat = action(g, p)
        for lam in squares:
            eig = list(
                nullspace(
                    [
                        [v - lam * (i == j) for j, v in enumerate(r)]
                        for i, r in enumerate(mat)
                    ],
                    p,
                )
            )
            for f in lines(eig, p):
                a = trace(f, p, chi)
                if a is not None:
                    totals[a] += mult
                    totals[-a] += mult
    assert size == p * (p * p - 1)
    assert set(totals) == set(target) and all(
        totals[a] == size * c for a, c in target.items()
    )
    print(
        f"F{p}: all {len(target)} trace fibers agree with the independent sum over {classes} PGL2 conjugacy classes.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables", nargs="+", type=Path)
    for path in parser.parse_args().tables:
        verify(path)
