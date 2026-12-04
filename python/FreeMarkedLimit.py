"""Exact rational certificate for the limiting error in a marked free group."""
from fractions import Fraction
from math import factorial


def arctan_bounds(x, terms):
    """Alternating enclosure for arctan(x), 0<x<1, with terms indexed from zero."""
    partial = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(terms))
    following = partial + (-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(partial,following), max(partial,following)


def cos_bounds(x, terms):
    """For 0<x<2, the cosine tail decreases once k>=1."""
    partial = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(terms))
    following = partial + (-1)**terms*x**(2*terms)/factorial(2*terms)
    return min(partial,following), max(partial,following)


def rational_interval():
    low5, high5 = arctan_bounds(Fraction(1,5),14)
    low239, high239 = arctan_bounds(Fraction(1,239),5)
    low_pi, high_pi = 16*low5-4*high239, 16*high5-4*low239
    lower, upper = (Fraction(n,10**14) for n in (55364761725791,55364761725792))
    assert 0 < low_pi*lower < high_pi*upper < 2
    def rhs(x):
        return (x-1)/(3*x+1)
    assert cos_bounds(high_pi*lower,14)[0] > rhs(lower)
    assert cos_bounds(low_pi*upper,14)[1] < rhs(upper)
    # cos(pi r) decreases, and (r-1)/(3r+1) increases on (0,1).
    return lower/2, upper/2


if __name__ == "__main__":
    print("strict lower and upper bounds for the limiting error:", *rational_interval())
