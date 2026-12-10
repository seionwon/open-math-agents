"""Count plane curves through prescribed collinear rational points over a finite field.

All counts are of nonzero homogeneous equations modulo scalar.  The all-r algorithm
uses projective linear interpolation, an avoidance Euler product, and Frobenius orbits.
The squarefree intersection algorithm independently uses the connected-graph recurrence.
"""
import argparse
import csv
from fractions import Fraction
from functools import cache
from math import comb, gcd, isqrt
import sys


def triangular(d):
    return d * (d + 1) // 2


@cache
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)


@cache
def mobius(n):
    return 1 if n == 1 else -sum(mobius(e) for e in divisors(n) if e < n)


def quotient(a, b):
    value, remainder = divmod(a, b)
    if remainder:
        raise ArithmeticError('The exact counting identity gave a nonintegral result')
    return value


def all_curves(q, d, r):
    if q < 2 or d < 0 or not 0 <= r <= q + 1:
        raise ValueError('Require q>=2, d>=0 and 0<=r<=q+1')
    dimension = triangular(d + 1) - min(r, d + 1)
    return quotient(q**dimension - 1, q - 1)


@cache
def avoiding(q, d, marks):
    return sum((-1)**j * comb(marks, j) * all_curves(q, d, j) for j in range(marks + 1))


@cache
def log_derivative(q, d, marks):
    """Coefficient of u^d in u times the logarithmic derivative of the avoidance series."""
    return (d * avoiding(q, d, marks)
            - sum(log_derivative(q, j, marks) * avoiding(q, d - j, marks) for j in range(1, d)))


@cache
def rational_avoiding(q, d, marks):
    return quotient(sum(mobius(e) * log_derivative(q, d // e, marks) for e in divisors(d)), d)


@cache
def absolute_avoiding(q, d, marks):
    value = rational_avoiding(q, d, marks)
    for orbit in divisors(d):
        if orbit > 1:
            exact_orbit_points = sum(mobius(orbit // e) * absolute_avoiding(q**e, d // orbit, marks)
                                     for e in divisors(orbit))
            value -= quotient(exact_orbit_points, orbit)
    return value


def counts(q, d, r):
    total = all_curves(q, d, r)
    if d < 1:
        return total, 0, 0
    result = []
    for counter in (rational_avoiding, absolute_avoiding):
        result.append(sum((-1)**j * comb(r, j) * counter(q, d, j) for j in range(r + 1)))
    rational, absolute = result
    if not 0 <= absolute <= rational <= total:
        raise ArithmeticError('Invalid irreducibility counts')
    return total, rational, absolute


@cache
def connected(q, n):
    """Complete labeled graph, one absent color and q-1 present colors per pair."""
    if n < 1 or q < 2:
        raise ValueError('Require n>=1, q>=2')
    return (q**comb(n, 2) - sum(comb(n - 1, j - 1) * connected(q, j) * q**comb(n - j, 2)
                                for j in range(1, n)))


def split_intersection(q, d):
    """Irreducible curves with a specified nonzero split squarefree restriction on the line."""
    if d > q + 1:
        raise ValueError('The line has only q+1 distinct rational points')
    return q**d * connected(q, d)



def squarefree_counts(q, weights):
    """Rational and absolute irreducibility for one normalized squarefree binary restriction.

    weights lists the degrees of its distinct monic closed points, including infinity
    when present. The restriction is assumed to exist over the specified finite field.
    """
    weights = tuple(sorted(weights))
    if q < 2 or not weights or any(w < 1 for w in weights):
        raise ValueError('Require a nonempty list of positive residue degrees and q>=2')
    rational = weighted_connected(q, weights)
    absolute = sum(mobius(e) * e**(len(weights)-1)
                   * weighted_connected(q**e, tuple(w//e for w in weights))
                   for e in divisors(gcd(*weights)))
    return rational, absolute


@cache
def weighted_connected(q, weights):
    """Rooted labeled component recurrence; quotient by equal weights in the subset sum."""
    from collections import Counter
    from itertools import product
    if len(weights) == 1:
        return q**triangular(weights[0])
    total = q**triangular(sum(weights))
    remaining = Counter(weights[1:])
    kinds = sorted(remaining)
    for profile in product(*(range(remaining[w]+1) for w in kinds)):
        selected = [weights[0]]
        choices = 1
        for w, k in zip(kinds, profile):
            selected.extend([w]*k)
            choices *= comb(remaining[w], k)
        if len(selected) < len(weights):
            complement = sum(weights)-sum(selected)
            total -= choices * weighted_connected(q, tuple(selected)) * q**triangular(complement)
    return total


def cut_bounds(q, d):
    """Certified elementary lower/upper bounds for the disconnected graph probability."""
    if d < 2:
        return Fraction(0), Fraction(0)
    lower = Fraction(d, q**(d - 1)) - Fraction(comb(d, 2), q**(2*d - 3))
    upper = sum(Fraction(comb(d, j), q**(j * (d - j))) for j in range(1, d//2 + 1))
    return max(Fraction(0), lower), min(Fraction(1), upper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('q', type=int, help='finite field size, a prime power')
    parser.add_argument('degree', type=int)
    parser.add_argument('points', type=int, nargs='?', help='omit to print every possible number of points')
    args = parser.parse_args()
    if args.q < 2 or args.degree < 0:
        parser.error('Require finite field size >=2 and nonnegative degree')
    divisor = next((i for i in range(2, isqrt(args.q) + 1) if args.q % i == 0), args.q)
    cofactor = args.q
    while cofactor % divisor == 0:
        cofactor //= divisor
    if cofactor != 1:
        parser.error('q must be a prime power')
    if args.points is not None and not 0 <= args.points <= args.q + 1:
        parser.error('The number of distinct points must be between 0 and q+1')
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('q', 'degree', 'points', 'all', 'irreducible_over_Fq', 'absolutely_irreducible'))
    point_counts = range(args.q + 2) if args.points is None else [args.points]
    for marks in point_counts:
        writer.writerow((args.q, args.degree, marks, *counts(args.q, args.degree, marks)))


if __name__ == '__main__':
    main()
