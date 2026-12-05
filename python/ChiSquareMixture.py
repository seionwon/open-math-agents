"""Enclose a weighted chi-square central tail by a positive gamma mixture.

Requires python-flint 0.9. Normalize the weighted sum to mean one. Inputs
are rational strings, so even/odd degrees and repeated/zero weights use
the same computation. All numerical operations after parsing use Arb.
"""
from fractions import Fraction
from flint import arb, ctx

ctx.prec = 144


def ball(q):
    q = Fraction(q)
    return arb(q.numerator) / q.denominator


def tail(degrees, weights, epsilon, tol_bits=85):
    weights = list(map(Fraction, weights))
    eps = Fraction(epsilon)
    if degrees < 2 or any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("Use chi-square degrees >= 2 and simplex weights.")
    if not 0 <= eps <= 1:
        raise ValueError("Use a normalized radius between zero and one.")
    if eps == 0:
        return arb(1)
    positive = [w for w in weights if w]
    alpha = Fraction(degrees, 2)
    scales = [w / alpha for w in positive]
    base = min(scales)
    ratios = [ball(1 - base / scale) for scale in scales]
    powers = [arb(1) for _ in ratios]
    mass = arb(1)
    for scale in scales:
        mass *= ball(base / scale) ** ball(alpha)
    coeffs = [mass]
    total = mass
    shape = ball(len(positive) * alpha)
    lo, hi = ball((1 - eps) / base), ball((1 + eps) / base)

    def central(j):
        return hi.gamma_lower(shape + j, regularized=1) - lo.gamma_lower(shape + j, regularized=1)

    inside = mass * central(0)
    sums = []
    j = 0
    while not 1 - total < arb(2) ** -tol_bits:
        j += 1
        if j > 4000:
            raise ArithmeticError("Mixture remainder has not reached the tolerance.")
        powers = [x * r for x, r in zip(powers, ratios)]
        sums.append(sum(powers))
        pj = ball(alpha) / j * sum(p * s for p, s in zip(reversed(coeffs), sums))
        coeffs.append(pj)
        total += pj
        inside += pj * central(j)
    residual = 1 - total
    return 1 - inside - arb(0).union(residual)


def radius_bound(n, degrees):
    if n < 2 or degrees < 2:
        raise ValueError("Use at least two weights and two degrees of freedom.")
    n = arb(n)
    shape = n * degrees / 2
    gap = n.log() - 1 + 1 / n
    root_a = (-shape * gap / 2).exp()
    candidates = [1 / ((shape + 1).sqrt() + 1), gap / (2 * (1 - 1 / n)),
                  (1 - root_a) / (shape * (n - 1))]
    return min(candidates) / 2


if __name__ == "__main__":
    weights = [["1/3"] * 3, ["1/2", "1/3", "1/6"], [1, 0, 0]]
    for k in (2, 3):
        print("K =", k, "uniform small-window theorem radius >=", radius_bound(3, k).str(13))
        for e in ("1/100", "1/5", "1/2", "1"):
            values = [tail(k, w, e) for w in weights]
            assert values[0] < values[1] and values[1] < values[2]
            print(e, *(x.str(13) for x in values))
