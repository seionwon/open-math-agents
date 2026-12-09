"""Exact two-factor divisor certificates in the central binomial window."""
from fractions import Fraction
from math import comb, isqrt, lcm


def primes_through(limit):
    prime = [True] * (limit + 1)
    prime[:2] = [False, False]
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for j in range(p*p, limit+1, p):
                prime[j] = False
    return [p for p in range(2, limit+1) if prime[p]]


def generated(scale, z, m, y, common, primes):
    assert m > 0 and z <= 2*m*m and 16*m <= y
    hits = []
    for p in primes:
        if 4*m < p <= 16*m:
            q = z // p + 1
            index = scale * p * q
            assert 1 <= q <= m and scale*z < index <= scale*(z+16*m)
            assert (scale*common*common) % index == 0
            hits.append(index)
    assert len(hits) == len(set(hits))
    return hits


if __name__ == "__main__":
    y = 1024
    common = lcm(*range(1, y+1))
    primes = primes_through(y)
    windows = incidences = 0
    for m in range(1, 65):
        for z in {m*m, 2*m*m, m*m + m//2, m*m + 1}:
            for scale in (1, 3, 17):
                hits = generated(scale, z, m, y, common, primes)
                incidences += len(hits)
                windows += 1
    print("Distinct-divisor windows", windows, "certified entries", incidences)
    for r in (2048, 3072, 4096):
        x = r//2
        m = isqrt(x)
        hits = generated(1, x, m, y, common, primes)
        certificate = sum(comb(r-1,k-1) for k in hits if k <= r)
        total = sum(comb(r-1,k-1) for k in range(1,r+1) if common**2 % k == 0)
        assert 0 < certificate <= total
        print("r", r, "constructed divisors", len(hits),
              "conditional lower bound", float(Fraction(certificate, 2**r-1)),
              "exact conditional probability", float(Fraction(total, 2**r-1)))
