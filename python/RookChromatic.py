"""Exact chromatic polynomial of the r by m rook graph, in (q)_k.

The histogram transfer counts partitions into non-attacking colour classes.
The independent checker uses inclusion-exclusion and matching polynomials.
Usage: python3 RookChromatic.py 3 8 [--interpolate]
"""
import argparse
import json
from collections import defaultdict
from math import factorial, perm


def coefficients(rows, columns):
    """Return a list indexed by the number of nonempty colour classes."""
    rows, columns = sorted((rows, columns))
    size = 1 << rows
    layer = {(0,) * size: 1}
    eligible = [[s for s in range(1, size) if not s & (1 << i)] for i in range(rows)]
    for _ in range(columns):
        following = defaultdict(int)
        for histogram, count in layer.items():
            available = list(histogram)
            output = list(histogram)

            def choose(i, ways):
                if i == rows:
                    following[tuple(output)] += ways
                    return
                bit = 1 << i
                output[bit] += 1
                choose(i + 1, ways)
                output[bit] -= 1
                for mask in eligible[i]:
                    choices = available[mask]
                    if choices == 0:
                        continue
                    available[mask] -= 1
                    output[mask] -= 1
                    output[mask | bit] += 1
                    choose(i + 1, ways * choices)
                    output[mask | bit] -= 1
                    output[mask] += 1
                    available[mask] += 1

            choose(0, count)
        layer = following
    answer = [0] * (rows * columns + 1)
    for hist, ways in layer.items():
        answer[sum(hist)] += ways
    return answer


def profiles(total, slots):
    if slots == 1:
        yield (total,)
    else:
        for n in range(total + 1):
            for tail in profiles(total - n, slots - 1):
                yield (n, *tail)


def matching_polynomial(column_counts):
    """Each available column may match one still-unused row, or none."""
    current = [0] * len(column_counts)
    current[0] = 1
    for mask, multiplicity in enumerate(column_counts):
        for _ in range(multiplicity):
            updated = current.copy()
            for used, count in enumerate(current):
                if count:
                    bits = mask & ~used
                    while bits:
                        bit = bits & -bits
                        updated[used | bit] += count
                        bits -= bit
            current = updated
    by_size = [0] * len(column_counts).bit_length()
    for mask, count in enumerate(current):
        by_size[mask.bit_count()] += count
    return tuple(by_size)


def evaluation_interpolant(rows, columns):
    """Evaluate all palettes by signed grouped matching counts, then interpolate."""
    rows, columns = sorted((rows, columns))
    d = rows * columns
    signed = defaultdict(int)
    for profile in profiles(columns, 1 << rows):
        multiplicity = factorial(columns)
        for c in profile:
            multiplicity //= factorial(c)
        holes = d - sum(mask.bit_count() * c for mask, c in enumerate(profile))
        signed[matching_polynomial(profile)] += (-1) ** holes * multiplicity
    values = [0] * (d + 1)
    for rook, multiplier in signed.items():
        if not multiplier:
            continue
        power = [1] + [0] * d
        for q in range(d + 1):
            values[q] += multiplier * power[d]
            if q < d:
                power = [sum(rook[j] * power[k-j] for j in range(min(k, rows)+1))
                         for k in range(d+1)]
    coeff = []
    while values:
        k = len(coeff)
        numerator, denom = values[0], factorial(k)
        assert numerator % denom == 0
        coeff.append(numerator // denom)
        values = [b-a for a, b in zip(values, values[1:])]
    return coeff


def deletion_contraction(rows, columns):
    """Labelled, memoized deletion/contraction with simplicial-vertex reduction."""
    from functools import cache

    n = rows * columns
    initial = tuple(sum(1 << j for j in range(n) if i != j and
                        (i // columns == j // columns or i % columns == j % columns))
                    for i in range(n))

    def remove(graph, v):
        bit = 1 << v
        lo = bit - 1
        return tuple((mask & lo) | ((mask >> 1) & ~lo)
                     for i, mask in enumerate(graph) if i != v)

    @cache
    def solve(graph):
        if not graph:
            return (1,)
        best = None
        for i, mask in enumerate(graph):
            others = mask
            defect = 0
            best_j = None
            largest = -1
            while others:
                bit = others & -others
                j = bit.bit_length() - 1
                misses = (mask & ~(graph[j] | bit)).bit_count()
                defect += misses
                if misses > largest:
                    best_j, largest = j, misses
                others -= bit
            if defect == 0:
                poly = solve(remove(graph, i))
                degree = mask.bit_count()
                return tuple(x - degree*y for x, y in zip((0, *poly), (*poly, 0)))
            candidate = (defect, i, best_j)
            if best is None or candidate < best:
                best = candidate
        _, u, v = best
        deleted = list(graph)
        deleted[u] &= ~(1 << v)
        deleted[v] &= ~(1 << u)
        contracted = deleted.copy()
        contracted[u] |= contracted[v]
        for j in range(len(graph)):
            if j != u and contracted[j] & (1 << v):
                contracted[j] |= 1 << u
        left = solve(tuple(deleted))
        right = solve(remove(contracted, v))
        return tuple(x-y for x, y in zip(left, (*right, 0)))

    result = solve(initial)
    states = solve.cache_info().currsize
    solve.cache_clear()
    return result, states


def value(coeff, q):
    return sum(c * perm(q, k) for k, c in enumerate(coeff) if k <= q)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=int)
    parser.add_argument("columns", type=int)
    parser.add_argument("--method", choices=["transfer", "samples"], default="transfer")
    parser.add_argument("--interpolate", action="store_true", help="cross-check both methods")
    parser.add_argument("--deletion", action="store_true")
    args = parser.parse_args()
    if min(args.rows, args.columns) < 0:
        parser.error("Board dimensions must be nonnegative")
    primary = coefficients if args.method == "transfer" else evaluation_interpolant
    other = evaluation_interpolant if args.method == "transfer" else coefficients
    result = primary(args.rows, args.columns)
    if args.interpolate:
        assert other(args.rows, args.columns) == result
    if args.deletion:
        monomials, _ = deletion_contraction(args.rows, args.columns)
        for q in range(len(result)):
            assert sum(c*q**k for k,c in enumerate(monomials)) == value(result,q)
    print(json.dumps(result))
