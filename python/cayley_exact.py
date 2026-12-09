"""Exact characteristic coefficients of the cyclic quotient of the permutahedron.

A tuple c represents sum_h c[h] z^h in Z[z]/(z**n-1). Evaluate at any
n-th root of unity to obtain the characteristic polynomial of a Fourier block.
"""
from itertools import permutations
from math import factorial


def cyclic_product(a, b):
    n = len(a)
    return tuple(sum(a[j] * b[(h-j) % n] for j in range(n)) for h in range(n))


def voltage_traces(n):
    """Trace of powers 1 through (n-1)! with integral displacement counts."""
    words = [(0,) + tail for tail in permutations(range(1, n))]
    index = {w: i for i, w in enumerate(words)}
    moves = [[] for w in words]
    for i, w in enumerate(words):
        for j in range(n-1):
            t = list(w)
            t[j], t[j+1] = t[j+1], t[j]
            v = t[0]
            representative = tuple((x-v) % n for x in t)
            moves[i].append((index[representative], v))
    degree = len(words)
    traces = [[0]*n for _ in range(degree+1)]
    for start in range(degree):
        active = {(start, 0): 1}
        for length in range(1, degree+1):
            following = {}
            for (i, h), count in active.items():
                for j, v in moves[i]:
                    key = (j, (v+h) % n)
                    following[key] = following.get(key, 0) + count
            active = following
            for h in range(n):
                traces[length][h] += active.get((start, h), 0)
    return traces


def characteristic(n):
    if n < 1:
        raise ValueError("n must be positive")
    degree = factorial(n-1)
    traces = voltage_traces(n)
    coefficients = [(1,) + (0,)*(n-1)]
    for j in range(1, degree+1):
        terms = [cyclic_product(coefficients[j-r], traces[r]) for r in range(1, j+1)]
        numerators = [sum(term[h] for term in terms) for h in range(n)]
        assert all(x % j == 0 for x in numerators)
        coefficients.append(tuple(-x//j for x in numerators))
    return coefficients


def at_fourth_root(coefficients, k):
    # Pair opposite powers. Each block is Hermitian, hence has real coefficients.
    out = []
    for c in coefficients:
        assert sum(a for h, a in enumerate(c) if k*h % 4 == 1) == sum(
            a for h, a in enumerate(c) if k*h % 4 == 3)
        out.append(sum(a for h, a in enumerate(c) if k*h % 4 == 0) -
                   sum(a for h, a in enumerate(c) if k*h % 4 == 2))
    return out


if __name__ == "__main__":
    assert characteristic(1) == [(1,), (0,)]
    assert characteristic(2) == [(1, 0), (0, -1)]
    c = characteristic(3)
    assert c == [(1, 0, 0), (0, 0, 0), (-2, -1, -1)]
    c = characteristic(4)
    actual = [at_fourth_root(c, k) for k in range(4)]
    assert actual == [
        [1, 0, -11, -4, 27, 12, -9],
        [1, 0, -7, 0, 7, 0, -1],
        [1, 0, -11, 4, 27, -12, -9],
        [1, 0, -7, 0, 7, 0, -1],
    ]
    for k, polynomial in enumerate(actual):
        print("S4", k, polynomial)
    c = characteristic(5)
    assert all(row[1] == row[4] and row[2] == row[3] for row in c)
    print("S5", len(c)-1, "coefficients beyond the leading term; inversion symmetry verified")
