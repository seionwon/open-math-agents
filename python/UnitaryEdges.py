"""Compute the odd-prime edge valuations in the five published unitary perfect numbers."""
from math import prod

EXAMPLES = (6, 60, 90, 87360, 146361946186458562560000)

def factors(n):
    remaining = n
    result = {}
    p = 2
    while p * p <= remaining:
        while remaining % p == 0:
            result[p] = result.get(p, 0) + 1
            remaining //= p
        p = 3 if p == 2 else p + 2
    if remaining > 1:
        result[remaining] = 1
    return result

def valuation(n, p):
    assert n > 0 and p >= 2
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k

def fermat_valuation(base, prime):
    assert base > 1 and base % prime
    modulus = prime
    k = 0
    while pow(base, prime - 1, modulus) == 1 % modulus:
        k += 1
        modulus *= prime
    return k

def audit(n):
    fac = factors(n)
    assert prod(p ** e for p, e in fac.items()) == n
    assert prod(1 + q ** e for q, e in fac.items()) == 2 * n
    edges = []
    for q, e in fac.items():
        for p, multiplicity in factors(1 + q ** e).items():
            if p == 2:
                continue
            assert p in fac and p != q
            k = valuation(e, p)
            m = e // p ** k
            seed = fermat_valuation(q, p)
            assert multiplicity == seed + k
            assert valuation(1 + q ** m, p) == seed
            edges.append((q, e, p, multiplicity, k, seed))
    for p, f in fac.items():
        if p != 2:
            assert sum(edge[3] for edge in edges if edge[2] == p) == f
    simple = sum(p != 2 and e == 1 for p, e in fac.items())
    target = [x for x in edges if x[4] == 0]
    print(f'{n}  {simple}  {len(edges)}  {len(target)}  {max((x[5] for x in target), default=0)}')
    return [(n, edge) for edge in target if simple >= 4 and edge[5] >= 2]

if __name__ == '__main__':
    print('n  simple_odd_primes  odd_edges  eligible_edges  max_valuation')
    exceptions = [edge for n in EXAMPLES for edge in audit(n)]
    print('Eligible edges with valuation at least two, for n with at least four simple odd prime factors:')
    print(exceptions)
