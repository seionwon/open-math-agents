"""Exact minimum installed capacity on finite undirected graphs with rational capacities.

The input to the CLI is JSON with vertices (an integer), edges (an array of
[u,v,capacity]), and k (the required cut capacity). Use integers or strings
such as "2/3" or "0.125" for exact inputs. The result is an array in original
edge order, or null if the capacity caps violate some cut.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm
import json
import sys


def determinant(matrix):
    """Fraction-free Gaussian elimination with row pivoting."""
    n = len(matrix)
    if n == 0:
        return 1
    rows = [list(row) for row in matrix]
    sign, previous = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            sign = -sign
        diagonal = rows[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                rows[i][j] = (rows[i][j] * diagonal - rows[i][k] * rows[k][j]) // previous
        previous = diagonal
    return sign * rows[-1][-1]


def cut_rows(n, edges):
    # Anchor vertex zero outside the cut to count each bipartition once.
    rows = set()
    for mask in range(2, 1 << n, 2):
        row = tuple(((mask >> a) ^ (mask >> b)) & 1 for a, b, _ in edges)
        rows.add(row)
    return sorted(rows)


def denominators(rows, edge_count):
    # If an active row is a coordinate bound, expand the determinant along
    # that row. The remaining determinant is a square minor of the cut rows.
    # Equal cut rows and the two sides of a cut give the same constraints.
    values = {1}
    columns = range(edge_count)
    for rank in range(1, min(len(rows), edge_count) + 1):
        for chosen_rows in combinations(rows, rank):
            for chosen_columns in combinations(columns, rank):
                minor = [[row[j] for j in chosen_columns] for row in chosen_rows]
                q = abs(determinant(minor))
                if q:
                    values.add(q)
    return sorted(values)


def best_on_grid(rows, caps, k, scale, incumbent):
    count = len(caps)
    containing = [[i for i, row in enumerate(rows) if row[j]] for j in range(count)]
    grid_caps = [int(scale * c) for c in caps]
    required = int(scale * k)
    remaining = [sum(c for c, present in zip(grid_caps, row) if present) for row in rows]
    installed = [0] * len(rows)
    point = [0] * count
    # Only look for a strict improvement on the previously attained cost.
    cost = sum(incumbent) * scale
    ceiling = (cost.numerator - 1) // cost.denominator
    best = None

    def visit(j, spent):
        nonlocal ceiling, best
        if spent > ceiling:
            return
        if any(used + rem < required for used, rem in zip(installed, remaining)):
            return
        if any(spent + required - used > ceiling for used in installed):
            return
        if j == count:
            best = tuple(Fraction(v, scale) for v in point)
            ceiling = spent - 1
            return
        active = containing[j]
        for i in active:
            remaining[i] -= grid_caps[j]
        low = max((required - installed[i] - remaining[i] for i in active), default=0)
        high = min(grid_caps[j], ceiling - spent)
        for value in range(max(0, low), high + 1):
            if spent + value > ceiling:
                break
            point[j] = value
            for i in active:
                installed[i] += value
            visit(j + 1, spent + value)
            for i in active:
                installed[i] -= value
        for i in active:
            remaining[i] += grid_caps[j]

    visit(0, 0)
    return best if best is not None else incumbent


def as_rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise ValueError("capacities and k must be integers or exact rational strings")
    return Fraction(value)


def minimum_installation(n, edges, k):
    if type(n) is not int or n < 0:
        raise ValueError("vertices must be a nonnegative integer")
    k = as_rational(k)
    edges = [(a, b, as_rational(cap)) for a, b, cap in edges]
    for a, b, cap in edges:
        if type(a) is not int or type(b) is not int or not (0 <= a < n and 0 <= b < n) or cap < 0:
            raise ValueError("all endpoints must be vertex indices and caps nonnegative")
    zero = [Fraction(0)] * len(edges)
    if k <= 0 or n < 2:
        return zero
    # Loops and zero-capacity edges can be assigned zero in an optimum.
    keep = [j for j, (a, b, cap) in enumerate(edges) if a != b and cap]
    useful = [edges[j] for j in keep]
    caps = [cap for _, _, cap in useful]
    rows = cut_rows(n, useful)
    if any(sum(c for c, present in zip(caps, row) if present) < k for row in rows):
        return None
    # A feasible incumbent from removing each edge's excess over its tightest cut.
    incumbent = caps.copy()
    slack = [sum(c for c, present in zip(caps, row) if present) - k for row in rows]
    for j, cap in enumerate(caps):
        affected = [i for i, row in enumerate(rows) if row[j]]
        reduction = min([cap, *(slack[i] for i in affected)])
        incumbent[j] -= reduction
        for i in affected:
            slack[i] -= reduction
    lower = Fraction(n, 2) * k  # sum the singleton cut constraints
    if sum(incumbent) > lower:
        L = lcm(k.denominator, *(cap.denominator for cap in caps))
        for q in denominators(rows, len(caps)):
            incumbent = best_on_grid(rows, caps, k, L * q, incumbent)
            if sum(incumbent) == lower:
                break
    for j, amount in zip(keep, incumbent):
        zero[j] = amount
    return zero


if __name__ == "__main__":
    request = json.load(sys.stdin)
    answer = minimum_installation(request["vertices"], request["edges"], request["k"])
    print(json.dumps(None if answer is None else [str(v) for v in answer]))
