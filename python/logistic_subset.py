"""Exact interval from a sign-randomization test. All sample inputs are rational."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import product
from random import Random


def subset_sums(data):
    sums = [(0, 0)]
    for x in data:
        sums += [(s+x, size+1) for s, size in sums]
    return sums


def interval(data, k):
    means = sorted(Q(s, size) for s, size in subset_sums(data) if size)
    if k == 0:
        return None, None  # both endpoints infinite
    if not 1 <= k <= (len(means)+1)//2:
        raise ValueError("k exceeds half the orbit size")
    return means[k-1], means[-k]


def check_orbit(magnitudes, k):
    scores = [sum(a*b for a, b in zip(magnitudes, signs))
              for signs in product((-1, 1), repeat=len(magnitudes))]
    order = sorted(scores)
    accepted = 0
    for signs, score in zip(product((-1, 1), repeat=len(magnitudes)), scores):
        lower = bisect_right(order, score)
        upper = len(order)-bisect_left(order, score)
        ranked = lower > k and upper > k
        if k and len(magnitudes) <= 7:
            lo, hi = interval([a*b for a, b in zip(magnitudes, signs)], k)
            assert (lo <= 0 <= hi) == ranked
        accepted += ranked
    assert accepted >= len(order)-2*k
    if len(set(scores)) == len(order):
        assert accepted == len(order)-2*k
    return len(scores)


if __name__ == "__main__":
    samples = list(map(Q, "0.39 0.68 0.82 1.35 1.38 1.62 1.70 1.71 1.85 2.14 2.89 3.69".split()))
    n = len(samples)
    k = (2**n)//40
    assert interval(samples, k) == (Q(337,300), Q(911,400))
    print("sample mean", sum(samples)/n, "k", k, "endpoints", interval(samples, k),
          "coverage", 1-Q(2*k, 2**n))
    rng = Random(256536)
    configurations = assignments = 0
    for n in range(1, 11):
        vectors = [[2**i for i in range(n)], [1]*n, [0]*n]
        vectors.extend([rng.randrange(0, 20) for i in range(n)] for _ in range(5))
        for vec in vectors:
            for k in sorted({0, 1, 2**(n-1), 2**n//8, 2**n//40}):
                assignments += check_orbit(vec, k)
                configurations += 1
    print("verified", configurations, "magnitude/level combinations and", assignments, "sign assignments")
