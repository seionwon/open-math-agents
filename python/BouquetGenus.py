"""Count oriented vertex rotations of a labelled bouquet whose dual is bipartite."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial


def content_polynomial(m, leg):
    """Coefficients of the hook's content polynomial, lowest power first."""
    coefficients = [1]
    for content in range(-leg, m - leg):
        next_coefficients = [0] * (len(coefficients) + 1)
        for degree, coefficient in enumerate(coefficients):
            next_coefficients[degree] += content * coefficient
            next_coefficients[degree + 1] += coefficient
        coefficients = next_coefficients
    return coefficients


def bipartite_counts(m):
    """Counts indexed by orientable genus; rotations are cyclic orders of 2m darts."""
    if m < 1:
        raise ValueError("give a positive number of loops")
    numerator = [0] * (2 * m + 1)
    for leg in range(m):
        hook = content_polynomial(m, leg)
        weight = (-1) ** leg * comb(m - 1, leg)
        for i, a in enumerate(hook):
            if a:
                for j, b in enumerate(hook):
                    numerator[i + j] += weight * a * b
    group_size = factorial(m)
    rotations_per_permutation = 2 ** (m - 1) * factorial(m - 1)
    result = {}
    for faces, coefficient in enumerate(numerator):
        if coefficient:
            factorizations, remainder = divmod(coefficient, group_size)
            assert remainder == 0 and factorizations > 0
            twice_genus = m + 1 - faces
            assert twice_genus >= 0 and twice_genus % 2 == 0
            result[twice_genus // 2] = factorizations * rotations_per_permutation
    assert sum(result.values()) == rotations_per_permutation * group_size
    return dict(sorted(result.items()))


def conditional_moments(m):
    """Exact mean and variance of genus conditioned on a bipartite dual."""
    if m < 1:
        raise ValueError("give a positive number of loops")
    harmonic = sum(Fraction(1, i) for i in range(1, m + 1))
    harmonic_square = sum(Fraction(1, i * i) for i in range(1, m + 1))
    covariance = sum(
        Fraction((-1) ** j * (m - j), m * j * j * comb(m, j)) for j in range(1, m)
    )
    return (m + 1 - 2 * harmonic) / 2, (harmonic - harmonic_square + covariance) / 2


def cycle_count(successor):
    visited = set()
    count = 0
    for start in range(len(successor)):
        if start in visited:
            continue
        count += 1
        vertex = start
        while vertex not in visited:
            visited.add(vertex)
            vertex = successor[vertex]
    return count


def check():
    for m in range(1, 10):
        counts = Counter()
        for perm in permutations(range(m)):
            faces = cycle_count(perm) + cycle_count([(v + 1) % m for v in perm])
            counts[(m + 1 - faces) // 2] += 1
        factor = 2 ** (m - 1) * factorial(m - 1)
        assert bipartite_counts(m) == {g: count * factor for g, count in counts.items()}
    for m in range(1, 41):
        counts = bipartite_counts(m)
        total = sum(counts.values())
        mean = sum(Fraction(g * c, total) for g, c in counts.items())
        variance = sum((g - mean) ** 2 * Fraction(c, total) for g, c in counts.items())
        assert (mean, variance) == conditional_moments(m)
        assert Fraction(total, factorial(2 * m - 1)) == Fraction(2**m, comb(2 * m, m))
    print("All permutations through nine loops agree; moments and total counts checked through forty loops.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, nargs="?")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    if args.m is not None:
        print("genus to two-colorable rotation count:", bipartite_counts(args.m))
        print("conditional mean and variance of genus:", *conditional_moments(args.m))
    if not args.check and args.m is None:
        parser.error("give a number of loops or --check")
