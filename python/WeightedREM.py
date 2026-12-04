"""Certified clipped-lognormal pressure proxy, using python-flint (Arb).

A band is given as multiplicity:logweight, both exact integers or rational
numbers (multiplicity must be a positive integer). Sigma is beta*sqrt(N).
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import ceil
from flint import arb, ctx, fmpq


def ball(q):
    q = Fraction(q)
    return arb(fmpq(q.numerator, q.denominator))


def clipped(bands, sigma, x):
    """Expected sum of min(exp(logweight + sigma*Normal - x), 1)."""
    scale = arb(2).sqrt() * sigma
    variance = sigma*sigma
    result = arb(0)
    for count, logweight in bands:
        gap = x - ball(logweight)
        above = (gap/scale).erfc()/2
        below = (-gap+variance)/scale
        result += count * (above + (-gap+variance/2).exp() * below.erfc()/2)
    return result


def root(bands, sigma, tolerance=Fraction(1, 10**10)):
    bands = tuple((c, Fraction(a)) for c, a in bands)
    sigma, tolerance = Fraction(sigma), Fraction(tolerance)
    if not bands or any(not isinstance(c, int) or c <= 0 for c, _ in bands):
        raise ValueError('every band needs a positive integer multiplicity')
    if sigma <= 0 or tolerance <= 0:
        raise ValueError('sigma and absolute tolerance must be positive')
    total = sum(c for c, _ in bands)
    lo = max(a for _, a in bands)
    # log(2*total) <= bit_length(2*total), so the upper bracket is rational.
    hi = lo + sigma*sigma/2 + (2*total).bit_length()
    old = ctx.prec
    ctx.prec = max(128, tolerance.denominator.bit_length()+48,
                   max(abs(a.numerator).bit_length() for _, a in bands)+48)
    try:
        while hi-lo > tolerance:
            mid = (lo+hi)/2
            probe = clipped(bands, ball(sigma), ball(mid))
            if probe > arb(1)/2:
                lo = mid
            elif probe < arb(1)/2:
                hi = mid
            else:
                # Strict monotonicity permits a certified shorter bracket even
                # if the midpoint is exactly the root.
                left, right = (lo+mid)/2, (mid+hi)/2
                if clipped(bands, ball(sigma), ball(left)) > arb(1)/2 and clipped(bands, ball(sigma), ball(right)) < arb(1)/2:
                    lo, hi = left, right
                else:
                    ctx.prec *= 2
        return lo, hi
    finally:
        ctx.prec = old


def rank_maximum(bands, sigma):
    """Enclose max(logweight + homogeneous pressure) using the last rank of each band."""
    ordered = sorted(bands, key=lambda p: p[1], reverse=True)
    k, best = 0, None
    sigma = ball(sigma)
    for count, weight in ordered:
        k += count
        logk = arb(k).log()
        critical = (2*logk).sqrt()
        # G = log k + sigma^2/2 - (sigma-sqrt(2 log k))_+^2/2.
        g = logk + sigma*sigma/2 - (sigma-critical).max(0)**2/2
        candidate = ball(weight) + g
        best = candidate if best is None else best.max(candidate)
    return best


def decimal_interval(lo, hi, places=9):
    scale = 10**places
    low, high = (lo*scale).__floor__(), ceil(hi*scale)

    def fmt(x):
        return ('-' if x < 0 else '') + f'{abs(x)//scale}.{abs(x)%scale:0{places}d}'
    return f'[{fmt(low)}, {fmt(high)}]'


def checks():
    # Brackets, two independently calibrated single-band expressions, band
    # splitting and exact translation equivariance with huge logweights.
    tol = Fraction(1, 10**11)
    cases = [[(1, 0)], [(1, -25), (37, 12)], [(2**128, -37), (10**90, -188)],
             [(1, 100000), (99, -100000)], [(7500, 0), (21, 25)]]
    tested = 0
    for bands in cases:
        for sigma in (Fraction(1, 20), Fraction(1), Fraction(9), Fraction(80)):
            lo, hi = root(bands, sigma, tol)
            assert hi-lo <= tol
            assert clipped(bands, ball(sigma), ball(lo)) > arb(1)/2
            assert clipped(bands, ball(sigma), ball(hi)) < arb(1)/2
            shift = Fraction(137, 8)
            shifted = root([(c, a+shift) for c, a in bands], sigma, tol)
            assert (lo+shift, hi+shift) == shifted
            split = [(1, a) for c, a in bands if c == 1]
            for c, a in bands:
                if c != 1:
                    split.extend([(c//2, a), (c-c//2, a)])
            assert root(split, sigma, tol) == (lo, hi)
            # The mean bounds from the scalar and rank-based proofs must intersect.
            rank = rank_maximum(bands, sigma)
            blocks = sum(c for c, _ in bands).bit_length()
            sig = ball(sigma)
            logL = arb(blocks).log()
            lower1 = ball(lo)-arb(4).log()-sig*(2*arb(12).log()).sqrt()
            upper1 = ball(hi)+sig*(2*arb(2).log()).sqrt()
            lower2 = rank-4*sig-arb(4).log()
            upper2 = rank+logL+sig*(2*logL).sqrt()
            assert lower1 <= upper2 and lower2 <= upper1
            tested += 1
    print(f'{tested} scalar enclosures, translations, band splits, and mean interval intersections')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    p.add_argument('--sigma', default='1')
    p.add_argument('--tolerance', default='1/10000000000')
    p.add_argument('bands', nargs='*', metavar='COUNT:LOGWEIGHT')
    args = p.parse_args()
    ctx.prec = 170
    if args.check:
        checks()
    if args.bands:
        bands = [(int(c), Fraction(a)) for c, a in (s.split(':', 1) for s in args.bands)]
        sigma = Fraction(args.sigma)
        lo, hi = root(bands, sigma, Fraction(args.tolerance))
        print('clipped log-scale', decimal_interval(lo, hi))
        print('rank proxy', rank_maximum(bands, sigma))
        print('mean log Z lower endpoint', ball(lo)-arb(4).log()-ball(sigma)*(2*arb(12).log()).sqrt())
        print('mean log Z upper endpoint', ball(hi)+ball(sigma)*(2*arb(2).log()).sqrt())
    if not args.check and not args.bands:
        p.error('supply a band or --check')


if __name__ == '__main__':
    main()
