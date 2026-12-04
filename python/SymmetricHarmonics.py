"""An exact basis of symmetric harmonic polynomials for uniform sphere probability.

Each row in the output represents polynomial / sqrt(norm_squared). Monomials are
indexed by their exponent tuples; all displayed coefficients and norms are rational.
The construction is by harmonic projection in the elementary symmetric functions.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial, prod


def add_multiple(dst, src, scalar):
    result = dst.copy()
    for exponent, value in src.items():
        new_value = result.get(exponent, 0) + scalar * value
        if new_value:
            result[exponent] = new_value
        else:
            result.pop(exponent, None)
    return result


def multiply(left, right):
    result = defaultdict(Fraction)
    for a, u in left.items():
        for b, v in right.items():
            result[tuple(s+t for s, t in zip(a, b))] += u * v
    return {a: v for a, v in result.items() if v}


def elementary(n, k):
    return {tuple(int(i in indices) for i in range(n)): Fraction(1)
            for indices in combinations(range(n), k)}


def laplacian(polynomial):
    result = defaultdict(Fraction)
    for a, coefficient in polynomial.items():
        for i, power in enumerate(a):
            if power >= 2:
                b = a[:i] + (power-2,) + a[i+1:]
                result[b] += power * (power-1) * coefficient
    return {a: v for a, v in result.items() if v}


def harmonic_part(n, d, polynomial):
    radius_squared = {tuple(2*int(i == j) for i in range(n)): Fraction(1) for j in range(n)}
    radius_power = {(0,)*n: Fraction(1)}
    derivative = polynomial
    projection = polynomial.copy()
    weight = Fraction(1)
    for j in range(1, d//2 + 1):
        derivative = laplacian(derivative)
        if not derivative:
            break
        radius_power = multiply(radius_power, radius_squared)
        weight /= -2*j*(2*d+n-2*j-2)
        projection = add_multiple(projection, multiply(radius_power, derivative), weight)
    return projection


def partitions(remaining, permitted):
    if remaining == 0:
        yield ()
        return
    for i, k in enumerate(permitted):
        if k > remaining:
            break
        for factors in partitions(remaining-k, permitted[i:]):
            yield (k,) + factors


@cache
def multi_factorial(a):
    return prod(factorial(k) for k in a)


def inner(n, d, p, q):
    total = sum((u*q.get(a, 0)*multi_factorial(a) for a, u in p.items()), Fraction(0))
    return total / prod(n+2*i for i in range(d))


def basis(n, d):
    if n < 1 or d < 0:
        raise ValueError('The dimension must be positive and the degree nonnegative')
    if n == 1:
        return [(tuple([1]*d), {(d,): Fraction(1)}, Fraction(1))] if d < 2 else []
    degrees = [k for k in range(1, min(n, d)+1) if k != 2]
    generators = {k: elementary(n, k) for k in degrees}
    result = []
    for factors in partitions(d, degrees):
        p = {(0,)*n: Fraction(1)}
        for k in factors:
            p = multiply(p, generators[k])
        p = harmonic_part(n, d, p)
        for _, previous, norm in result:
            overlap = inner(n, d, previous, p)
            if overlap:
                p = add_multiple(p, previous, -overlap / norm)
        norm = inner(n, d, p, p)
        if norm <= 0:
            raise ArithmeticError('Dependent projected generators in a quotient basis')
        result.append((factors, p, norm))
    return result


@cache
def sphere_moment(exponents):
    if any(a % 2 for a in exponents):
        return Fraction(0)
    n = len(exponents)
    numerator = prod(prod(range(1, a, 2)) for a in exponents)
    denominator = prod(n+2*j for j in range(sum(exponents)//2))
    return Fraction(numerator, denominator)


def verify(rows):
    for i, (_, p, norm) in enumerate(rows):
        assert not laplacian(p)
        n = len(next(iter(p)))
        for j in range(n-1):
            swapped = {a[:j]+(a[j+1], a[j])+a[j+2:]: value for a, value in p.items()}
            assert swapped == p
        for k, (_, q, _) in enumerate(rows[:i+1]):
            product = multiply(p, q)
            integral = sum(value*sphere_moment(a) for a, value in product.items())
            assert integral == (norm if i == k else 0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, help='number of variables')
    parser.add_argument('d', type=int, help='homogeneous degree')
    parser.add_argument('--verify', action='store_true', help='check by direct integration of monomials')
    args = parser.parse_args()
    rows = basis(args.n, args.d)
    if args.verify:
        verify(rows)
    for factors, p, norm in rows:
        print('elementary degrees =', factors, ' norm_squared =', norm)
        for a, value in sorted(p.items(), reverse=True):
            print(' ', a, value)
