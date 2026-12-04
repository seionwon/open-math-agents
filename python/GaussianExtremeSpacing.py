"""Verified enclosures for P(log(Ymax/Ysecond) <= v), Y_i iid chi-square(1).

Requires python-flint. Inputs are exact decimal strings or rational numbers.
Run with --check or give n and v, for example 1000000 1/1000000.
"""
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import count
from math import floor

from flint import arb, ctx, fmpq


def ball(value):
    q = Fraction(value)
    return arb(fmpq(q.numerator, q.denominator))


@dataclass(frozen=True)
class Point:
    value: Fraction | None
    distribution: arb
    close_probability: arb


@dataclass(frozen=True)
class Tile:
    left: Point
    right: Point
    lower: arb
    upper: arb


def certificate(n, v, rtol=Fraction(1, 1000), max_intervals=200000):
    """Return rigorous lower and upper Arb endpoints with relative width <= rtol."""
    if not isinstance(n, int) or n < 2:
        raise ValueError('n must be an integer at least two')
    v, rtol = Fraction(v), Fraction(rtol)
    if not 0 < rtol < 1:
        raise ValueError('relative tolerance must lie between zero and one')
    if v <= 0:
        return arb(0), arb(0), 0
    if max_intervals < 2:
        raise ValueError('at least two intervals are needed')
    # Preserve sufficient precision in both 1-u and 1-S(exp(v)*y)/S(y).
    ctx.prec = max(160, n.bit_length() + max(0, v.denominator.bit_length()-v.numerator.bit_length())
                   + rtol.denominator.bit_length() + 100)
    dilation = (ball(v)/2).exp()
    tolerance = ball(rtol)
    index = count()
    def point(y):
        z = (ball(y)/2).sqrt()
        u = z.erfc()
        dist = (1-u)**(n-1)*(1+(n-1)*u)
        close = 1-(dilation*z).erfc()/u
        return Point(y, dist, close)
    def make_tile(left, right):
        weight = right.distribution-left.distribution
        return Tile(left, right, weight*left.close_probability, weight*right.close_probability)
    def entry(tile):
        # The floating score only chooses which interval to subdivide next.
        width = tile.upper - tile.lower
        return -float(width.mid()), next(index), tile
    initial = make_tile(Point(Fraction(0), arb(0), arb(0)), Point(None, arb(1), arb(1)))
    work = [entry(initial)]
    lower, upper = initial.lower, initial.upper
    while len(work) < max_intervals:
        if (upper.upper()-lower.lower()) <= tolerance*lower.lower():
            return lower.lower(), upper.upper(), len(work)
        _, _, tile = heappop(work)
        x, y = tile.left.value, tile.right.value
        cut = (2*x+1) if y is None else (x+y)/2
        center = point(cut)
        a, b = make_tile(tile.left, center), make_tile(center, tile.right)
        heappush(work, entry(a))
        heappush(work, entry(b))
        lower += a.lower + b.lower - tile.lower
        upper += a.upper + b.upper - tile.upper
    raise RuntimeError('requested enclosure did not converge with this interval budget')


def closed_two(v):
    return 4*(ball(v)/2).exp().atan()/arb.pi()-1 if v > 0 else arb(0)


def elementary(n, v):
    """Return explicit analytic bounds. Use a dyadic near-maximal runner threshold."""
    x = ball(v)
    if x <= 0:
        return arb(0), arb(0)
    L = arb(n).log()
    # A second-order harmonic upper bound H_n <= log(n)+gamma+1/(2n).
    harmonic_upper = L + arb.const_euler() + arb(1)/(2*n)
    upper = -(-x/2 - x.expm1()*(harmonic_upper-1)).expm1()
    # Any positive threshold works. This choice also handles small n.
    chosen = max(Fraction(1, 8), Fraction(floor(float((2*L-3*L.log()).mid())*32), 32))
    y = ball(chosen)
    u = (y/2).sqrt().erfc()
    tail = 1-(1-u)**(n-1)*(1+(n-1)*u)
    lower = -(-x.expm1()*y/2).expm1()*tail
    return lower, upper


def run_tests():
    from math import log
    for v in (Fraction(-1), Fraction(0), Fraction(1,10000), Fraction(1,8), Fraction(1), Fraction(4)):
        lo, hi, _ = certificate(2, v)
        truth = closed_two(v)
        assert lo <= truth <= hi
    for n in (3, 10, 100, 10000, 10**6, 10**9):
        for v in (Fraction(1,n), Fraction(1,10), Fraction(1,1), Fraction(3,1)):
            lo, hi, _ = certificate(n, v, Fraction(1,500))
            a, b = elementary(n,v)
            assert a <= hi and lo <= b
            if v < 1:
                assert a <= lo and hi <= b
    for n in (10, 1000, 10**6, 10**9):
        v=Fraction(1,n)
        lo, hi, pieces = certificate(n, v, Fraction(1,10000))
        estimate=(lo+hi)/2
        offset=log(n)-0.5*log(log(n))-0.5*log(3.141592653589793)+0.5772156649015329-0.5
        print(f'n={n:>10d}  v=1/n  lower={float(lo):.11g}  upper={float(hi):.11g}  '
              f'n*P≈{float(n*estimate):.7f}  second-order approximation={offset:.7f}  intervals={pieces}')
    print('30 closed-form and finite-bound cases passed')


if __name__ == '__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,nargs='?')
    p.add_argument('v',type=Fraction,nargs='?')
    p.add_argument('--rtol',type=Fraction,default=Fraction(1,1000))
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    if args.check:
        run_tests()
    elif args.n is None or args.v is None:
        p.error('give n and v or --check')
    else:
        lo,hi,pieces=certificate(args.n,args.v,args.rtol)
        print(f'lower {lo.str(24)}\nupper {hi.str(24)}\nintervals {pieces}')
