"""Finite real Haar-compression formulas. Uses only exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial


def characteristic(sites):
    """Monic polynomial, in descending order."""
    c = [Q(1)]
    for x in sites:
        c = [u - x*v for u, v in zip(c + [0], [0] + c)]
    return c


def expected_polynomial(sites, n):
    """Expected monic polynomial of the scaled n-dimensional compression."""
    m = len(sites)
    if not 1 <= n <= m:
        raise ValueError("require 1 <= n <= len(sites)")
    c = characteristic(sites)
    return [c[j]*Q(comb(n, j), comb(m, j))*Q(m, n)**j for j in range(n+1)]


def corners_step(sites, weights):
    """Unscaled conditional polynomial for a specified squared normal."""
    if len(sites) != len(weights) or sum(weights) != 1 or min(weights) < 0:
        raise ValueError("require a probability vector indexed by the sites")
    c = [Q(0)] * len(sites)
    for i, w in enumerate(weights):
        poly = characteristic(sites[:i] + sites[i+1:])
        c = [a + w*b for a, b in zip(c, poly)]
    return c


def frobenius_correction(sites, n):
    m = len(sites)
    if not 1 <= n <= m:
        raise ValueError("invalid compression dimension")
    if n == m:
        return Q(0)
    return Q(m-n, n*(m-1)*(m+2)) * (m*sum(sites)**2 + (m-2)*sum(x*x for x in sites))


def isolated_spike_bias(spikes, m, n):
    """Leading expectation displacement for fixed distinct positive spikes."""
    if not 1 <= len(spikes) <= n <= m or min(spikes) <= 0 or len(set(spikes)) != len(spikes):
        raise ValueError("require distinct positive sites and k <= n <= m")
    if n == m:
        return [Q(0)] * len(spikes)
    scale = Q(m*(m-n), n*(m-1)*(m+2))
    return [scale*sum(Q(a*b, a-b) for b in spikes if b != a) for a in spikes]


def verify():
    sites = [Q(-2), Q(1), Q(1), Q(5)]
    coeffs = characteristic(sites)
    assert corners_step(sites, [Q(1,4)]*4) == [c*Q(4-i,4) for i,c in enumerate(coeffs[:-1])]
    assert expected_polynomial(sites, len(sites)) == coeffs
    assert sum(isolated_spike_bias([8,3,1], 64, 16)) == 0

    # In dimension four mix coordinate and Hadamard subspaces in proportion
    # 1/3 to 2/3, then permute all four coordinates uniformly. Diagonal,
    # mixed diagonal and squared off-diagonal moments match real Haar.
    m = 4
    for n in range(1, m+1):
        coord = [[Q(i == j and i < n) for j in range(m)] for i in range(m)]
        had = [[sum(Q((-1)**(((i^j)&h).bit_count()), m) for h in range(n))
                for j in range(m)] for i in range(m)]
        for w in (sites, [1,2,3,5]):
            T = S = D = Q(0)
            scale = Q(m,n)
            for base, mixture in ((coord,Q(1,3)), (had,Q(2,3))):
                mass = mixture/factorial(m)
                for p in permutations(range(m)):
                    T += mass*sum(w[i]*scale*base[p[i]][p[i]] for i in range(m))
                    for i in range(m):
                        for j in range(m):
                            v = scale*base[p[i]][p[j]]
                            S += mass*w[i]*w[j]*v*v
                            D += mass*w[i]*w[j]*(v-(i==j))**2
            C = frobenius_correction(w, n)
            assert (T, S, D) == (sum(w), sum(x*x for x in w) + C, C)
    print("Exact trace, trace-square and deviation checks passed for all dimensions 1..4.")
    print("Expected polynomial for", sites, "at n=2:", expected_polynomial(sites, 2))
    print("Leading biases for spikes 8,3,1 at m=64,n=16:", isolated_spike_bias([8,3,1],64,16))


if __name__ == "__main__":
    verify()
