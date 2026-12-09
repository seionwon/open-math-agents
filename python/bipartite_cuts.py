"""Enumerate bipartite min-cuts and certify proximity to the planted-vertex law."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb


def cut_masks(a, b):
    # Fix the color of left vertex 0 to remove complementary duplicates.
    rows = []
    for mask in range(1, 1 << (a+b-1)):
        colors = mask << 1
        edges = 0
        for i in range(a):
            for j in range(b):
                if ((colors >> i) ^ (colors >> (a+j))) & 1:
                    edges |= 1 << (b*i+j)
        rows.append(edges)
    return sorted(rows, key=int.bit_count)


def min_cut(g, cuts):
    best = g.bit_count()
    for c in cuts:
        hit = (g & c).bit_count()
        if hit < best:
            best = hit
            if not best:
                break
    return best


def histogram(a, b):
    masks = cut_masks(a, b)
    return Counter((min_cut(g, masks), g.bit_count()) for g in range(1 << (a*b)))


def supported(a, b, k):
    if not 0 <= k <= a:
        return set()
    lo = 0 if k == 0 else a+b-1 if k == 1 else b*k
    return set(range(lo, a*(b-1)+k+1))


def realize(a, b, k, e):
    """Exhibit the whole interval by filling outside one protected column."""
    if e not in supported(a, b, k):
        raise ValueError("edge count outside feasible interval")
    keep = 0
    if k == 0:
        graph = set()
    elif k == 1:
        graph = {(i, 0) for i in range(a)} | {(0, j) for j in range(b)}
        keep = b-1
    else:
        graph = {((j-h) % a, j) for j in range(a) for h in range(k)}
        graph |= {((-h) % a, j) for j in range(a, b) for h in range(k)}
    for i in range(a):
        for j in range(b):
            if len(graph) < e and j != keep:
                graph.add((i, j))
    assert len(graph) == e
    return sum(1 << (b*i+j) for i, j in graph)


@cache
def bin_mass(n, k, p):
    return comb(n, k)*p**k*(1-p)**(n-k) if 0 <= k <= n else F(0)


@cache
def bin_tail(n, k, p):
    return sum((bin_mass(n, i, p) for i in range(min(n, k)+1)), F(0))


def planted_tv_bound(n, k, p):
    """Rigorous finite upper bound for total variation of entire graph laws."""
    if not 0 <= k < n or not 0 < p < 1:
        raise ValueError("need 0 <= k < n and 0 < p < 1")
    rare_cut = F(0)
    for m in range(2, n+1):
        for s in range(m+1):
            t = m-s
            multiplicity = comb(n, s)*comb(n, t)
            if m == n:
                multiplicity = F(multiplicity, 2)  # same cut with complementary shores
            rare_cut += multiplicity*bin_tail(n*m-2*s*t, k, p)
    outside = bin_tail(n-1, k, p)
    edge_in = bin_tail(n-1, k-1, p)
    # Ordered deficient vertex pairs, classified by side and their shared edge.
    duplicate = (2*n*(n-1)*bin_tail(n, k, p)**2 +
                 2*n*n*((1-p)*outside**2+p*edge_in**2))
    mean_w = 2*n*bin_mass(n, k, p)
    return min(F(1), (rare_cut+duplicate)/mean_w)


def edge_law_check(n, counts, p):
    for k in range(n):
        support = supported(n, n, k)
        raw = {e: counts[k, e]*p**e*(1-p)**(n*n-e) for e in support}
        total = sum(raw.values())
        exact = [raw.get(e, F(0))/total for e in range(n*n+1)]
        planted = [bin_mass(n*(n-1), e-k, p) for e in range(n*n+1)]
        tv = sum(abs(a-b) for a, b in zip(exact, planted))/2
        assert tv <= planted_tv_bound(n, k, p)
        expectation = sum(e*x for e, x in enumerate(exact))
        assert abs(expectation-(k+p*n*(n-1))) <= n*n*tv
        if n == 4 and p == F(1, 2):
            print("4x4", "k", k, "conditional E", expectation, "edge-count TV", tv)


if __name__ == "__main__":
    total = witnesses = 0
    for a in range(1, 5):
        for b in range(a, 8):
            if a*b > 18:
                continue
            counts = histogram(a, b)
            total += sum(counts.values())
            masks = cut_masks(a, b)
            for k in range(a+2):
                actual = {e for (cut, e), count in counts.items() if cut == k and count}
                assert actual == supported(a, b, k)
                for e in actual:
                    graph = realize(a, b, k, e)
                    assert graph.bit_count() == e and min_cut(graph, masks) == k
                    witnesses += 1
            if a == b and a >= 2:
                for p in (F(1, 3), F(1, 2), F(3, 4)):
                    edge_law_check(a, counts, p)
    print(total, "graphs enumerated;", witnesses, "separate construction witnesses")
    for n in (16, 32, 48, 64):
        print("TV upper bounds n =", n, [float(planted_tv_bound(n, k, F(1, 2))) for k in range(3)])
