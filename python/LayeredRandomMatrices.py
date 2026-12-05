"""Exact matching polynomial and rank of a chain of complete bipartite layers."""
from fractions import Fraction
from itertools import product
from math import comb, factorial
from collections import defaultdict


def expected_charpoly(sizes, variances):
    if not sizes or len(variances) != len(sizes)-1 or any(n < 0 for n in sizes):
        raise ValueError("use one nonnegative size per layer and one variance per interface")
    # Keys give (number of last-layer vertices already used, matching size).
    dp = {(0, 0): 1}
    for n, m, var in zip(sizes, sizes[1:], variances):
        new = defaultdict(int)
        for (used, total), weight in dp.items():
            for j in range(min(n-used, m) + 1):
                choices = comb(n-used, j) * comb(m, j) * factorial(j)
                new[j, total+j] += weight * choices * var ** j
        dp = new
    result = [0] * (sum(sizes) + 1)
    for (_, j), count in dp.items():
        result[sum(sizes)-2*j] += (-1) ** j * count
    return result


def forced_zeros(sizes):
    skip = take = 0
    for n in sizes:
        skip, take = max(skip, take), skip + n
    return 2 * max(skip, take) - sum(sizes)


def edges_and_dimension(sizes):
    offset = 0
    edges = []
    for n, m in zip(sizes, sizes[1:]):
        edges.extend((offset+i, offset+n+j) for i in range(n) for j in range(m))
        offset += n
    return edges, sum(sizes)


def check_all_signs(sizes):
    from flint import fmpz_mat
    edges, n = edges_and_dimension(sizes)
    total = [0] * (n+1)
    least_nullity = n
    for signs in product((-1,1), repeat=len(edges)):
        mat = fmpz_mat(n,n)
        for (i,j), sign in zip(edges, signs):
            mat[i,j] = mat[j,i] = sign
        coeff = mat.charpoly()
        for i in range(n+1):
            total[i] += int(coeff[i])
        least_nullity = min(least_nullity, n-mat.rank())
    assert [Fraction(t, 2 ** len(edges)) for t in total] == expected_charpoly(sizes,[1]*(len(sizes)-1))
    assert least_nullity == forced_zeros(sizes)
    return 2 ** len(edges)


if __name__ == '__main__':
    tested = 0
    for k in range(1,5):
        for sizes in product(range(1,4), repeat=k):
            poly = expected_charpoly(sizes,[1]*(k-1))
            assert next(i for i,v in enumerate(poly) if v) == forced_zeros(sizes)
            edges, _ = edges_and_dimension(sizes)
            if len(edges) <= 10:
                tested += check_all_signs(sizes)
    print('Verified exact characteristic polynomials for',tested,'signed matrices')
    for sizes in [(2,3,2), (2,3,4,2), (3,1,3,1,3)]:
        print('sizes',sizes,'zeros',forced_zeros(sizes),'coefficients in ascending powers',
              expected_charpoly(sizes,[1]*(len(sizes)-1)))
