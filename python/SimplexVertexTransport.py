"""Exact enclosures for W2 from uniform simplex volume to its uniform vertices.

For the right simplex, d may be any positive integer. All quantile, area
and expected-cost bounds are rational. An independent grid transport
certificate for the triangle compares with a linear assignment on finite
samples. The latter optional check uses SciPy.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, log, sqrt


def right_cdf(d, t):
    return sum((-1)**j * comb(d, j) * max(0, 1 - j*t)**d for j in range(d + 1))


def integrated_tail(d, u):
    return sum(F((-1)**(j+1)*comb(d, j), j*(d+1)) * max(0, 1-j*u)**(d+1)
               for j in range(1, d+1))


def right_threshold_cost(d, mass=None, bits=70):
    if not isinstance(d, int) or d < 1 or bits < 1:
        raise ValueError("d and bits must be positive integers")
    q = F(1, d+1) if mass is None else F(mass)
    if not 0 <= q <= 1:
        raise ValueError("origin mass outside [0,1]")
    lo, hi = F(0), F(1)
    for _ in range(bits):
        mid = (lo + hi) / 2
        if right_cdf(d, mid) < q:
            lo = mid
        else:
            hi = mid
    def dual(t):
        return F(2*d, (d+1)*(d+2)) + (1-q)*(1-2*t) - 2*integrated_tail(d, t)
    # Derivative of this concave dual is 2(q-F). Its maximizer is the quantile.
    lower = max(dual(lo), dual(hi))
    upper = min(dual(lo) + 2*(q-right_cdf(d, lo))*(hi-lo),
                dual(hi) + 2*(right_cdf(d, hi)-q)*(hi-lo))
    assert 0 <= lower <= upper
    return (lo, hi), (lower, upper)


def regular_sq(d, edge=F(1)):
    k = d+1
    harmonic = sum(F(1, j) for j in range(1, k+1))
    return edge**2 * (1+F(2, k+1)-2*harmonic/k)/2


def clip(poly, value):
    """Clip a counterclockwise polygon by the affine inequality value(x)>=0."""
    if not poly:
        return []
    output = []
    prev = poly[-1]
    for cur in poly:
        a, b = value(prev), value(cur)
        if (a < 0) != (b < 0):
            t = a/(a-b)
            output.append(tuple(x+t*(y-x) for x, y in zip(prev, cur)))
        if b >= 0:
            output.append(cur)
        prev = cur
    return output


def polygon_moments(poly):
    """Signed area and the first x,y moments by triangulation from the origin."""
    area = xint = yint = F(0)
    for (x,y),(s,t) in zip(poly,poly[1:]+poly[:1]):
        half = (x*t-y*s)/2
        area += half
        xint += half*(x+s)/3
        yint += half*(y+t)/3
    return area,xint,yint


def triangle_checks():
    tri = [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
    for u in [F(i,19) for i in range(20)]:
        origin = clip(clip(tri,lambda z:u-z[0]),lambda z:u-z[1])
        first = clip(clip(tri,lambda z:z[0]-u),lambda z:z[0]-z[1])
        second = clip(clip(tri,lambda z:z[1]-u),lambda z:z[1]-z[0])
        o,a,b = map(polygon_moments,(origin,first,second))
        assert 2*o[0] == right_cdf(2,u) and a[0] == b[0]
        assert 2*(o[0]+a[0]+b[0]) == 1
        # On the two non-origin cells, the incremental cost is 1-2max(x,y).
        cost = F(1,3)+2*(a[0]+b[0])-4*(a[1]+b[2])
        expected = F(1,3)+(1-right_cdf(2,u))*(1-2*u)-2*integrated_tail(2,u)
        assert cost == expected
    _, (l,h) = right_threshold_cost(2)
    # (2 sqrt(6)/27)^2 = 8/243. These comparisons use rational arithmetic.
    assert l*l <= F(8,243) <= h*h
    assert regular_sq(2)==F(5,36)
    for q in [F(i,10) for i in range(11)]:
        _, (l,h) = right_threshold_cost(1,q)
        expected = (q**3+(1-q)**3)/3
        assert l <= expected <= h


def discrete_check(length):
    import numpy as np
    from scipy.optimize import linear_sum_assignment
    # Points in triples form a sample invariant under swapping x and y.
    # Coordinates avoiding threshold ties are unnecessary for discrete transport.
    points = [(i/length,j/length) for i in range(length+1) for j in range(length+1-i)]
    size = len(points)
    if size%3:
        raise ValueError("Choose a triangular grid with cardinality divisible by three")
    sites = np.tile(np.array([[0.,0.],[1.,0.],[0.,1.]]),(size//3,1))
    grid = np.array(points)
    costs = ((grid[:,None,:]-sites[None,:,:])**2).sum(axis=2)
    rows,cols = linear_sum_assignment(costs)
    exact = costs[rows,cols].mean()
    gains = np.sort(2*grid.max(axis=1)-1)
    threshold = (grid**2).sum(axis=1).mean()-gains[size//3:].sum()/size
    assert abs(exact-threshold)<1e-12
    return size,exact


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--grid",type=int,help="optional independent finite transportation check, e.g. 18")
    args=parser.parse_args()
    triangle_checks()
    for d in (1,2,3,4,8,16,25):
        (lo,hi),(a,b)=right_threshold_cost(d)
        print(f"d={d:2} threshold={float((lo+hi)/2):.13f}  right W2²={float((a+b)/2):.13f}  "
              f"certified width < {float(b-a)+1e-90:.2e}  regular unit-edge W2²={float(regular_sq(d)):.11f}")
    print("Regular unit-edge triangle W1 =", (F(1,3)+log(3)/4)/sqrt(3))
    if args.grid:
        print("Independent discrete triangle assignment:", discrete_check(args.grid))
