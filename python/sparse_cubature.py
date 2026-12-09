"""Rational sample compression and independent checks of the two risk formulas."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random


def mean(xs):
    xs = list(xs)
    return sum(xs, F(0)) / len(xs)


def affine_dependence(features, active):
    # Gauss--Jordan on the columns (1, feature vector). One free column
    # suffices to produce a null vector when active has more than q+1 entries.
    rows = [[F(1) for _ in active]]
    rows += [[F(features[i][j]) for i in active] for j in range(len(features[0]))]
    pivots = []
    for col in range(len(active)):
        row = len(pivots)
        pivot = next((r for r in range(row, len(rows)) if rows[r][col]), None)
        if pivot is None:
            continue
        rows[row], rows[pivot] = rows[pivot], rows[row]
        scale = rows[row][col]
        rows[row] = [x/scale for x in rows[row]]
        for r in range(len(rows)):
            if r != row:
                multiple = rows[r][col]
                rows[r] = [x-multiple*y for x, y in zip(rows[r], rows[row])]
        pivots.append(col)
        if len(pivots) == len(rows):
            break
    free = next((j for j in range(len(active)) if j not in pivots), None)
    if free is None:
        return None
    vector = [F(0) for _ in active]
    vector[free] = F(1)
    for r, j in enumerate(pivots):
        vector[j] = -rows[r][free]
    return vector


def compress(features):
    """Return positive normalized weights on original sample indices."""
    if not features or any(len(x) != len(features[0]) for x in features):
        raise ValueError("need a nonempty rectangular feature table")
    weights = {i: F(1, len(features)) for i in range(len(features))}
    while True:
        active = list(weights)
        direction = affine_dependence(features, active)
        if direction is None:
            return weights
        step = min(weights[i]/v for i, v in zip(active, direction) if v > 0)
        weights = {i: weights[i]-step*v for i, v in zip(active, direction)
                   if weights[i]-step*v > 0}


def conditional_check(h, target):
    n = len(h)
    rows = list(map(mean, h))
    cols = list(map(mean, zip(*h)))
    grand = mean(rows)
    observed = mean((mean(h[i][j] for i, j in enumerate(sigma))-target)**2
                    for sigma in permutations(range(n)))
    loss = sum((h[i][j]-rows[i]-cols[j]+grand)**2
               for i, j in product(range(n), repeat=2)) / (n*n*(n-1))
    assert observed == (grand-target)**2 + loss


def dependent_check(h, n):
    b = len(h)
    joint = mean(h[i][i] for i in range(b))
    grand = mean(map(mean, h))
    g = [[F(h[i][j]+h[j][i], 2) for j in range(b)] for i in range(b)]
    first = [mean(row)-grand for row in g]
    rest = [[g[i][j]-grand-first[i]-first[j] for j in range(b)] for i in range(b)]
    interaction = mean(mean(x*x for x in row) for row in rest)
    # Enumerate every iid label tuple. The check evaluates both estimators from
    # raw H, independently of the centered terms in the closed formula.
    estimates = []
    for sample in product(range(b), repeat=n):
        a = mean(h[i][i] for i in sample)
        u = mean(h[sample[i]][sample[j]] for i, j in permutations(range(n), 2))
        estimates.append((a, u))
    for eta in (F(0), F(1, 3), F(n-1, n), F(1), F(-1, 4)):
        bias = eta*(grand-joint)
        linear = [(1-eta)*(h[i][i]-joint)+2*eta*first[i] for i in range(b)]
        risk = bias*bias + mean(x*x for x in linear)/n + 2*eta*eta*interaction/(n*(n-1))
        errors = [(1-eta)*a+eta*u-joint for a, u in estimates]
        assert mean(errors) == bias and mean(e*e for e in errors) == risk


if __name__ == "__main__":
    rng = Random(58663)
    matrices = 0
    for q in range(6):
        for n in range(1, 14):
            for _ in range(2):
                table = [[rng.randrange(-3, 4) for _ in range(q)] for _ in range(n)]
                w = compress(table)
                assert len(w) <= q+1 and sum(w.values()) == 1 and min(w.values()) > 0
                assert all(sum(v*table[i][j] for i, v in w.items()) ==
                           mean(row[j] for row in table) for j in range(q))
                matrices += 1
    print(matrices, "positive exact compression tests")
    for n in range(2, 8):
        for _ in range(6):
            h = [[rng.randrange(-7, 8) for _ in range(n)] for _ in range(n)]
            conditional_check(h, F(rng.randrange(-4, 5), 3))
    print(36, "permutation tables verified exhaustively")
    for b in range(1, 5):
        for n in range(2, 6):
            for _ in range(3):
                h = [[rng.randrange(-5, 6) for _ in range(b)] for _ in range(b)]
                dependent_check(h, n)
    print(240, "dependent finite-population risk and bias tests")
