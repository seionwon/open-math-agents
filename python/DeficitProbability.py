"""Finite-horizon certificates for a three-point, positive-mean jump law.

Steps -2,+1,+2 have respective weights 1,3,2 out of six. Strict ruin
means that a reserve has fallen below zero. Python integers count paths.
"""
from fractions import Fraction
from decimal import Decimal, localcontext
import argparse


def certified(n):
    weights = [(-2, 1), (1, 3), (2, 2)]
    denominator = 1
    counts = []
    for k in range(1, n + 1):
        def value(x):
            if x < 0:
                return denominator
            return counts[x] if x < len(counts) else 0
        following = [sum(w * value(x + step) for step, w in weights)
                     for x in range(2 * k)]
        denominator *= 6
        counts = following
    rho = Fraction(185, 216)
    mean = Fraction(sum(counts), denominator)
    return ([Fraction(x, denominator) for x in counts],
            rho ** n, (mean, mean + 3 * rho ** n))


def decimal_bounds(lo, hi, digits=13):
    scale = 10 ** digits
    def fmt(x):
        return f'{x // scale}.{x % scale:0{digits}d}'
    lower = (lo * scale).__floor__()
    upper = (hi * scale).__ceil__()
    return fmt(lower) + ' .. ' + fmt(upper)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--horizon', type=int, default=220)
    args = parser.parse_args()
    if args.horizon < 1:
        parser.error('choose a positive horizon')
    counts, err, mean = certified(args.horizon)
    with localcontext() as ctx:
        ctx.prec = max(70, args.horizon // 5)
        xi = (Decimal(5).sqrt() - 3) / 2
        a = (1-xi) / (2-4*xi)
        b = xi * (1-2*a)
        for x in (0, 1, 2, 5, 10):
            lo = counts[x] if x < len(counts) else 0
            hi = lo + err * Fraction(2,3) ** x
            print('reserve', x, decimal_bounds(lo, hi))
            check = Fraction(a * Decimal('0.5') ** x + b * xi ** x)
            assert lo <= check <= hi
        assert mean[0] <= Fraction(2*a+b/(1-xi)) <= mean[1]
        print('mean all-time deficit', decimal_bounds(*mean))
