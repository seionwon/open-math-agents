"""Exact finite formula for ds = |z^2-1| |dz| on the complex plane.

Rational complex inputs are represented by pairs of fractions. The answer is
the minimum of at most five sums of square roots of nonnegative rationals.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

FACES = tuple(product((-1, 0, 1), (-1, 1)))
LEFT, RIGHT = (F(-1), F(0)), (F(1), F(0))
TWO_THIRDS = F(2, 3)


def develop(z):
    x, y = z
    return (x*x*x/3 - x*y*y - x, x*x*y - y*y*y/3 - y)


def faces(z):
    x, y = z
    disc = 3*x*x - y*y - 3
    return tuple((region, side) for region, side in FACES
                 if side*y >= 0 and ((region == 0 and disc <= 0) or
                                      (region != 0 and disc >= 0 and region*x >= 0)))


def interface(u, v):
    """Real developed interval shared by two different closed faces."""
    i, sign = u
    j, other = v
    if i == j:
        assert sign != other
        return { -1: (None, TWO_THIRDS), 0: (-TWO_THIRDS, TWO_THIRDS),
                  1: (-TWO_THIRDS, None) }[i]
    if abs(i-j) != 1:
        return None
    vertex = TWO_THIRDS if min(i, j) == -1 else -TWO_THIRDS
    if sign != other:
        return vertex, vertex
    return (vertex, None) if min(i, j) == -1 else (None, vertex)


def meets_real_interval(w, z, bounds):
    if bounds is None:
        return False
    x, y = w
    a, b = z
    lo, hi = bounds
    if y == b:
        return y == 0 and (lo is None or max(x, a) >= lo) and (hi is None or min(x, a) <= hi)
    if y*b > 0:
        return False
    crossing = (b*x - y*a)/(b-y)
    return (lo is None or lo <= crossing) and (hi is None or crossing <= hi)


def visible(p, q):
    u, v = develop(p), develop(q)
    return any(f == g or meets_real_interval(u, v, interface(f, g))
               for f in faces(p) for g in faces(q))


def radicands(p, q):
    p = tuple(map(F, p))
    q = tuple(map(F, q))
    candidates = []
    for via in ((), (LEFT,), (RIGHT,), (LEFT, RIGHT), (RIGHT, LEFT)):
        route = (p,) + via + (q,)
        if all(visible(a, b) for a, b in zip(route, route[1:])):
            values = []
            for a, b in zip(route, route[1:]):
                u, v = develop(a), develop(b)
                values.append((u[0] - v[0])**2 + (u[1] - v[1])**2)
            candidates.append(tuple(values))
    assert candidates
    return candidates


def bracket(p, q, places=12):
    """A rigorous interval for the minimum, with rational endpoints."""
    scale = 10**places
    boxes = []
    for route in radicands(p, q):
        lo = hi = 0
        for s in route:
            num, den = s.numerator*scale**2, s.denominator
            root = isqrt(num // den)
            lo += root
            hi += root + (root*root*den < num)
        boxes.append((lo, hi))
    return F(min(lo for lo, _ in boxes), scale), F(min(hi for _, hi in boxes), scale)


def real_primitive(x):
    """Continuous primitive of |x²−1|, normalized to vanish at zero."""
    if x < -1:
        return x**3/3 - x - 2*TWO_THIRDS
    if x > 1:
        return x**3/3 - x + 2*TWO_THIRDS
    return x - x**3/3


if __name__ == "__main__":
    line = [F(k, 4) for k in range(-12, 13)]
    real = 0
    for a, b in product(line, repeat=2):
        lower, upper = bracket((a,0), (b,0))
        exact = abs(real_primitive(a) - real_primitive(b))
        assert lower <= exact <= upper and upper-lower <= F(3,10**12)
        lower, upper = bracket((0,a), (0,b))
        exact = abs((a + a**3/3) - (b + b**3/3))
        assert lower <= exact <= upper
        real += 2
    rng = Random(488780)
    def point():
        return F(rng.randrange(-18, 19), 5), F(rng.randrange(-18, 19), 5)
    for _ in range(250):
        p, q, z = point(), point(), point()
        bounds = bracket(p, q, 10)
        assert bounds == bracket(q, p, 10)
        assert bounds == bracket((-p[0], -p[1]), (-q[0], -q[1]), 10)
        assert bounds == bracket((p[0], -p[1]), (q[0], -q[1]), 10)
        assert bounds[0] <= bracket(p, z, 10)[1] + bracket(z, q, 10)[1]
        u, v = develop(p), develop(q)
        assert (u[0]-v[0])**2+(u[1]-v[1])**2 <= bounds[1]**2
    print("Exact axis cases:", real, "rational triangle and symmetry checks:",250)
    for p,q in [((-2,0),(1,0)),((-1,0),(1,0)),((0,1),(0,-1)),((1,2),(-2,1))]:
        l,u = bracket(p,q)
        print(p,q,"minimum of radical lists",radicands(p,q),"bracket",l,u)
