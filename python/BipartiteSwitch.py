"""Exact finite verification of the checkerboard Stein pair. Python 3.10+."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm


def tables(n, m, d, heights):
    """Enumerate the entire labelled fixed-margin fiber by extending one row."""
    choices = [sum(1 << j for j in v) for v in combinations(range(m), d)]

    def extend(prefix, remaining):
        if len(prefix) == n:
            if not any(remaining):
                yield tuple(prefix)
            return
        next_n = n - len(prefix) - 1
        for row in choices:
            rest = [c - ((row >> j) & 1) for j, c in enumerate(remaining)]
            if all(0 <= c <= next_n for c in rest):
                yield from extend(prefix + [row], rest)
    yield from extend([], heights)


def psd(matrix):
    """Exact rational Schur complements also handle a singular pivot."""
    a = [list(map(Q, row)) for row in matrix]
    while a:
        pivot = a[0][0]
        if pivot < 0 or (pivot == 0 and any(a[0][1:])):
            return False
        if pivot == 0:
            a = [row[1:] for row in a[1:]]
        else:
            a = [[a[i][j] - a[i][0] * a[0][j] / pivot
                  for j in range(1, len(a))] for i in range(1, len(a))]
    return True


def verify(n, m, d, heights, weights):
    assert sum(heights) == n * d and len(weights) == len(heights) == m
    r = min(d, m - d)
    assert r > 0
    unit = lcm(*range(1, r + 1))
    mass = n * n * r * unit
    alpha = Q(2, n * r)
    p = [Q(c, n) for c in heights]
    vrow = sum(w*w*c for w, c in zip(weights, p)) + sum(sorted(
        [w*w*(1-2*c) for w, c in zip(weights, p)], reverse=True)[:d])
    vcol = max(2*w*w*h*(1-c) for w, h, c in zip(weights, heights, p))
    kernels = {}
    square_regular = n == m and heights == [d]*m and weights == [1]*m
    square_records = {}
    records = list(tables(n, m, d, heights))
    assert records
    oriented = 0
    for table in records:
        transition = Counter()
        mean = [[0]*m for _ in range(n)]
        row_square = [[0]*n for _ in range(n)]
        col_square = [[0]*m for _ in range(m)]
        for i in range(n):
            for k in range(n):
                plus = [a for a in range(m) if (table[i] & ~table[k]) >> a & 1]
                minus = [b for b in range(m) if (table[k] & ~table[i]) >> b & 1]
                assert len(plus) == len(minus) <= r
                for a in plus:
                    for b in minus:
                        units = unit // len(plus)
                        flipped = list(table)
                        mask = (1 << a) | (1 << b)
                        flipped[i] ^= mask
                        flipped[k] ^= mask
                        transition[tuple(flipped)] += units
                        oriented += 1
                        # Signed nonzero entries of X-X'.
                        sa, sb = weights[a], -weights[b]
                        for u, sign in ((i, 1), (k, -1)):
                            mean[u][a] += units * sign * sa
                            mean[u][b] += units * sign * sb
                            for v, other in ((i, 1), (k, -1)):
                                row_square[u][v] += units * sign * other * (sa*sa + sb*sb)
                        for u, w in ((a, sa), (b, sb)):
                            for v, z in ((a, sa), (b, sb)):
                                col_square[u][v] += 2 * units * w * z
        hold = mass - sum(transition.values())
        assert hold >= 0
        transition[table] += hold
        kernels[table] = transition
        assert sum(transition.values()) == mass
        for i in range(n):
            for j in range(m):
                x = (Q((table[i] >> j) & 1) - p[j]) * weights[j]
                assert mean[i][j] == mass * alpha * x
        for square, bound in ((row_square, vrow), (col_square, vcol)):
            dim = len(square)
            assert psd([[2 * mass * alpha * bound * (i == j) - square[i][j]
                         for j in range(dim)] for i in range(dim)])
        if square_regular:
            sigma = Q(d*(n-d), n)
            square_records[table] = (row_square, col_square)
            for i in range(n):
                for k in range(n):
                    gram = (table[i] & table[k]).bit_count() - Q(d*d, n)
                    exact = sigma * ((i == k) - Q(1, n)) + gram/n
                    assert row_square[i][k] == 2 * mass * alpha * exact
    for table, (row, col) in square_records.items():
        trans = tuple(sum(((table[i] >> j) & 1) << i for i in range(n)) for j in range(n))
        trow, tcol = square_records[trans]
        for left, right in ((row, tcol), (col, trow)):
            bound = Q(d*(n-d), n) + Q(r, 2)
            assert psd([[4 * mass * alpha * bound * (i == j) - left[i][j] - right[i][j]
                         for j in range(n)] for i in range(n)])
    for state, kernel in kernels.items():
        for other, weight in kernel.items():
            assert kernels[other][state] == weight
    return len(records), oriented


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='include the 5 by 5 degree-two fiber')
    args = parser.parse_args()
    cases = [(n, n, d, [d]*n, [1]*n) for n in range(2, 5) for d in range(1, n)]
    cases += [(3, 4, 2, [3, 1, 1, 1], [0, -2, 3, 1]),
              (4, 5, 2, [1, 2, 3, 0, 2], [-1, 2, 0, 3, -2]),
              (5, 4, 2, [4, 3, 2, 1], [1, -2, 3, 1]),
              (4, 6, 3, [3, 0, 4, 1, 2, 2], [-3, 1, 2, 0, -1, 3])]
    if args.full:
        cases += [(5, 5, 2, [2]*5, [1]*5)]
    totals = [0, 0]
    for case in cases:
        result = verify(*case)
        totals = [a+b for a, b in zip(totals, result)]
        print(f'{case[:3]} heights={case[3]}: {result[0]} tables, {result[1]} switches', flush=True)
    print(f'{len(cases)} fibers, {totals[0]} tables, {totals[1]} oriented switches', flush=True)


if __name__ == '__main__':
    main()
