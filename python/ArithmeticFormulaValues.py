"""Exact counts and sampling for ordered arithmetic formulas of fixed leaf count.

Multiplication by 1 is forbidden. Sampling uses a uniform Catalan core via
Rémy growth, fair operation labels, and a uniform weak composition for the
forced unary additions. Left/right orientations of those additions have
the same multiplicity for every composition and do not affect the value.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb, log
from random import Random
from statistics import median


@lru_cache(maxsize=24)
def core_weights(n):
    """Counts indexed by k-1, where k is the number of terminal cherries."""
    if n < 2:
        raise ValueError("the Catalan core starts at two leaves")
    N = n - 2
    weight = 1 << N
    result = [weight]
    for m in range(N // 2):
        numerator = weight * (N - 2 * m) * (N - 2 * m - 1)
        weight, remainder = divmod(numerator, (2 * m + 2) * (m + 2))
        assert remainder == 0
        result.append(weight)
    return tuple(result)


@lru_cache(maxsize=24)
def cumulative_weights(n):
    return tuple(accumulate(core_weights(n)))


def sample(n, rng):
    """Return terminal count, largest positive subtree size, and exact value."""
    if n == 1:
        return 0, 1, 1
    prefix = cumulative_weights(n)
    k = bisect_right(prefix, rng.randrange(prefix[-1])) + 1
    # A new branch is inserted directly above a uniformly chosen old vertex.
    parent = [-1]
    left = [-1]
    right = [-1]
    product = [False]
    root = 0
    for _ in range(k - 1):
        at = rng.randrange(len(parent))
        up = parent[at]
        leaf = len(parent)
        branch = leaf + 1
        parent.extend((branch, up))
        if up < 0:
            root = branch
        elif left[up] == at:
            left[up] = branch
        else:
            right[up] = branch
        parent[at] = branch
        lo, hi = (at, leaf) if rng.getrandbits(1) else (leaf, at)
        left.extend((-1, lo))
        right.extend((-1, hi))
        product.extend((False, bool(rng.getrandbits(1))))
    # Stars and bars, one chain at each core vertex (including the root).
    boundaries = [-1] + sorted(rng.sample(range(n - 2), 2 * k - 2)) + [n - 2]
    chains = [q - p - 1 for p, q in zip(boundaries, boundaries[1:])]
    assert len(chains) == len(left) and sum(chains) == n - 2 * k
    order = [root]
    for pos in order:
        if left[pos] >= 0:
            order.extend((left[pos], right[pos]))
    val = [0] * len(left)
    width = [0] * len(left)
    for pos in reversed(order):
        a, b = left[pos], right[pos]
        if a < 0:
            val[pos], width[pos] = 2, 1
        elif product[pos]:
            val[pos], width[pos] = val[a] * val[b], width[a] + width[b]
        else:
            val[pos], width[pos] = val[a] + val[b], max(width[a], width[b])
        val[pos] += chains[pos]
    return k, width[root], val[root]


def exact_joint(limit):
    """Independent recursion at the original root (no skeleton sampling)."""
    counts = [Counter(), Counter({(0, 1, 1): 1})]
    for n in range(2, limit + 1):
        dist = Counter()
        for i in range(1, n):
            j = n - i
            for (k, width, x), u in counts[i].items():
                for (h, size, y), v in counts[j].items():
                    cherries = k + h + int(i == j == 1)
                    dist[cherries, max(width, size), x + y] += u * v
                    if i > 1 and j > 1:
                        dist[cherries, width + size, x * y] += u * v
        counts.append(dist)
    return counts


def check(limit=19):
    counts = exact_joint(limit)
    states = formulas = 0
    for n in range(2, limit + 1):
        by_cherries = Counter()
        for (k, size, val), multiplicity in counts[n].items():
            assert 2 ** size <= val <= n ** size
            assert n <= val
            by_cherries[k] += multiplicity
        assert tuple(by_cherries[k] for k in range(1, n // 2 + 1)) == core_weights(n)
        for k, weight in enumerate(core_weights(n), 1):
            m = k - 1
            catalan = comb(2 * m, m) // (m + 1)
            assert weight == catalan * (1 << m) * comb(n - 2, 2 * m) * (1 << (n - 2 * k))
        states += len(counts[n])
        formulas += sum(counts[n].values())
    # Empirical frequencies are only a test of the sampler; all asserted
    # identities above use the exact integer recursion.
    rng = Random(281138)
    feasible = 0
    for n in range(2, limit + 1):
        for _ in range(250):
            assert sample(n, rng) in counts[n]
            feasible += 1
    print(f"Exact validation, 2..{limit} leaves: {states} joint states, "
          f"{formulas:,} formulas, {feasible} sampled triples in their exact supports.")


def simulate(sizes, repetitions):
    # Value given in Theorem 1.1 of Adhikari et al. for fair signs.
    alpha = 0.815226
    rng = Random(20261205)
    print("n  samples  med(K/n)  med(L/n^alpha)  med(log(V)/n^alpha)  q10..q90(log(V)/n^alpha)")
    for n in sizes:
        records = [sample(n, rng) for _ in range(repetitions)]
        scale = n ** alpha
        ratios = sorted(log(v) / scale for _, _, v in records)
        print(n, repetitions, f"{median(k/n for k, _, _ in records):.4f}",
              f"{median(w/scale for _, w, _ in records):.4f}", f"{median(ratios):.4f}",
              f"{ratios[(repetitions-1)//10]:.4f}..{ratios[(9*(repetitions-1))//10]:.4f}",
              flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--sizes", nargs="+", type=int)
    parser.add_argument("--samples", type=int, default=400)
    args = parser.parse_args()
    if args.check or not args.sizes:
        check()
    if args.sizes:
        simulate(args.sizes, args.samples)
