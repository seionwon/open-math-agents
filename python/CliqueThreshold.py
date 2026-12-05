"""Certified sharp constants and exhaustive checks of tree boundary messages.

The variable u satisfies epsilon=exp(-u/(r-1)) (1+u/r).  Arb validates
each bisection sign.  Python integers verify the tree rule for every fixed
boundary assignment of the displayed finite examples.
"""
from fractions import Fraction
from math import comb, factorial
from flint import arb, ctx

ctx.prec = 220


def exact(x):
    q = Fraction(x)
    return arb(q.numerator) / q.denominator


def size_fraction(r, u):
    return (-u / (r - 1)).exp() * (1 + u / r)


def bracket(r, epsilon):
    eps = exact(epsilon)
    lo, hi = Fraction(0), Fraction(1)
    assert size_fraction(r, exact(lo)) > eps > size_fraction(r, exact(hi))
    for _ in range(110):
        m = (lo + hi) / 2
        f = size_fraction(r, exact(m))
        if f > eps:
            lo = m
        elif f < eps:
            hi = m
        else:
            raise ArithmeticError("Increase working precision")
    return arb(exact((lo+hi)/2), exact((hi-lo)/2))


def threshold(r, epsilon):
    u = bracket(r, epsilon)
    q = u * u.exp()
    intensity = q / (r*(r-1))
    assert q > 1 and q < arb(1).exp()
    c = ((factorial(r)*intensity).log() / comb(r, 2)).exp()
    return intensity, c, q / arb(1).exp()


def interval(x, digits=10):
    denom = 10**digits
    left = int((x * denom).lower().floor().unique_fmpz())
    right = int((x * denom).upper().ceil().unique_fmpz())
    def show(value):
        return f"{value//denom}.{value%denom:0{digits}d}"
    return f"({show(left)}, {show(right)})"


def validate_tree(branches):
    """Each root edge has two child vertices; branches lists their child-edge counts."""
    children = {}
    edges = []
    leaves = []
    next_vertex = 1
    def add_edge(v):
        nonlocal next_vertex
        pair = (next_vertex, next_vertex+1)
        next_vertex += 2
        children.setdefault(v, []).append(pair)
        edges.append(sum(1 << w for w in (v, *pair)))
        return pair

    for degrees in branches:
        pair = add_edge(0)
        for v, degree in zip(pair, degrees, strict=True):
            for _ in range(degree):
                leaves.extend(add_edge(v))

    boundary_mask = sum(1 << w for w in leaves)
    best = {}
    for selected in range(1 << next_vertex):
        if any(selected & edge == edge for edge in edges):
            continue
        outside = selected & boundary_mask
        count = selected.bit_count()
        includes_root = bool(selected & 1)
        if outside not in best or count > best[outside][0]:
            best[outside] = (count, includes_root)
        elif count == best[outside][0]:
            best[outside] = (count, best[outside][1] and includes_root)

    def forced(v, boundary):
        if (1 << v) & boundary_mask:
            return bool(boundary & (1 << v))
        return not any(all(forced(w, boundary) for w in edge)
                       for edge in children.get(v, ()))

    for boundary, (_, expected) in best.items():
        assert forced(0, boundary) == expected
    assert len(best) == 2**len(leaves)
    return len(best)



def density_bounds(r, endpoint, bins=2048, depth=120, start=0):
    """Enclose rho at endpoint by integrating finite-depth exterior bounds."""
    end = Fraction(endpoint)
    start = Fraction(start)
    assert 0 <= start < end
    initial = arb(1)
    if start:
        target = exact(r*(r-1)*start)
        assert target < arb(1).exp()
        lo, hi = Fraction(0), Fraction(1)
        for _ in range(110):
            m = (lo+hi)/2
            value = exact(m)*exact(m).exp()
            if value < target:
                lo = m
            elif value > target:
                hi = m
            else:
                raise ArithmeticError("Increase working precision")
        u = arb(exact((lo+hi)/2), exact((hi-lo)/2))
        initial = size_fraction(r, u)
    step = (end-start) / bins
    low, high = arb(0), arb(0)
    exponent = arb(r)/(r-1)
    factor = r*(r-1)
    for i in range(bins):
        ql = exact(factor*(start+i*step))
        qr = exact(factor*(start+(i+1)*step))
        zl, zu = arb(0), arb(1)
        for _ in range(depth):
            zl, zu = (-qr*zu).exp(), (-ql*zl).exp()
        low += zl**exponent
        high += zu**exponent
    return initial-exact(step)*high, initial-exact(step)*low


if __name__ == "__main__":
    count = sum(validate_tree(degrees) for degrees in [
        ((1, 1),), ((1, 2),), ((0, 2), (1, 0)), ((1, 1), (1, 1))])
    print(f"{count} boundary assignments verified against exhaustive maximum-independent-set search.")
    for r, eps in [(3, "0.81"), (3, "0.85"), (3, "0.89"),
                   (4, "0.90"), (4, "0.92"), (5, "0.94")]:
        d, c, rate = threshold(r, eps)
        print(f"r={r} epsilon={eps} lambda={interval(d)} c={interval(c)} contraction={interval(rate)}")
    low, _ = density_bounds(3, "0.458", bins=512, depth=200, start="0.453")
    _, high = density_bounds(3, "0.467", bins=512, depth=200, start="0.453")
    assert low > exact("0.807") > high
    print("Triangle epsilon=0.807: 0.458 < lambda_* < 0.467.")
    c_lo = (exact("2.748").log()/3).exp()
    c_hi = (exact("2.802").log()/3).exp()
    print("Threshold multiplier endpoints:", interval(c_lo), interval(c_hi))
