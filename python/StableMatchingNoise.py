"""Check the random-transposition bounds for proposer-optimal Gale–Shapley."""
from collections import deque
from itertools import combinations, permutations, product
from math import log, sqrt
from random import Random


def matches(proposers, recipients):
    """Proposers list candidates in order. Recipients map candidates to rank."""
    n = len(proposers)
    pending = deque(range(n))
    tried = [0] * n
    held = [-1] * n
    while pending:
        i = pending.popleft()
        j = proposers[i][tried[i]]
        tried[i] += 1
        old = held[j]
        if old < 0 or recipients[j][i] < recipients[j][old]:
            held[j] = i
            if old >= 0:
                pending.append(old)
        else:
            pending.append(i)
    result = [-1] * n
    for j, i in enumerate(held):
        result[i] = j
    return tuple(result), sum(tried)


def inverse(order):
    rank = [0] * len(order)
    for i, j in enumerate(order):
        rank[j] = i
    return rank


def check_small(n):
    """Enumerate every profile, all its neighbors, and iterate their exact kernel."""
    import numpy as np

    perms = list(permutations(range(n)))
    perm_id = {p: i for i, p in enumerate(perms)}
    ranks = [inverse(p) for p in perms]
    pairs = list(combinations(range(n), 2))
    base = len(perms)
    choices = [[0] * len(pairs) for _ in perms]
    for i, p in enumerate(perms):
        for h, (a, b) in enumerate(pairs):
            changed = list(p)
            changed[a], changed[b] = changed[b], changed[a]
            choices[i][h] = perm_id[tuple(changed)]
    profiles = np.array(list(product(range(base), repeat=2*n)), dtype=np.int32)
    count = len(profiles)
    ids = np.arange(count, dtype=np.int32)
    neighbors = []
    for coordinate in range(2*n):
        position = profiles[:, coordinate]
        stride = base ** (2*n-1-coordinate)
        for h in range(len(pairs)):
            new = np.array(choices)[:, h][position]
            column = ids + (new - position)*stride
            assert np.array_equal(column[column], ids)
            neighbors.append(column)
    adjacent = np.array(neighbors, dtype=np.int32)
    matched = np.zeros((count, n), dtype=np.int32)
    total_proposals = 0
    for ix, p in enumerate(profiles):
        ps = [perms[t] for t in p[:n]]
        rs = [ranks[t] for t in p[n:]]
        m, q = matches(ps, rs)
        # Verify stability directly and compare every stable alternative for optimality.
        pr = [inverse(row) for row in ps]
        def stable(alt):
            inv = inverse(alt)
            return all(pr[i][j] >= pr[i][alt[i]] or rs[j][i] >= rs[j][inv[j]]
                       for i in range(n) for j in range(n))
        assert stable(m)
        assert all(not stable(alt) or all(pr[i][m[i]] <= pr[i][alt[i]] for i in range(n)) for alt in perms)
        matched[ix] = m
        total_proposals += q
    changed_edges = np.count_nonzero(np.any(matched[adjacent] != matched, axis=2))
    assert changed_edges * n*n <= 2 * total_proposals * adjacent.shape[0]
    f = (matched[:, 0] == 0).astype(float)
    assert int(f.sum())*n == count
    ranks0 = np.array([r[0] for r in ranks])
    r, s = ranks0[profiles[:, 0]], ranks0[profiles[:, n]]
    xx = (np.arange(n)+1)/log(n)
    yy = (np.arange(n)+1)*log(n)/n
    h = np.maximum(0, 1 - (xx[:, None]+yy[None, :])/4)
    centered = h - h.mean(axis=1)[:, None] - h.mean(axis=0)[None, :] + h.mean()
    g = centered[r, s]
    lam = 1-2/(n*(n-1))
    def step(v):
        return v[adjacent].mean(axis=0)
    assert np.max(np.abs(step(g)-lam*g)) < 2e-12
    # Independently test every elementary doubly centered rank table.
    for a, b in product(range(n), repeat=2):
        probe = ((r==a)-1/n)*((s==b)-1/n)
        assert np.max(np.abs(step(probe)-lam*probe)) < 2e-12
    # Compare the tagged couple with a direct full-matching overlap at one step.
    direct = np.mean(matched[adjacent, :] == matched)
    assert abs(direct - n*np.mean(f*step(f))) < 2e-12
    v = f.copy()
    for t in range(21):
        if t % 2 == 0:
            lhs = (n*np.mean(f*g))**2*lam**t
            rhs = n*np.mean(f*v) * n*np.mean(g*g)
            assert lhs <= rhs+2e-12
        v = step(v)
    print(f'n={n}: {count:,} profiles, {adjacent.size:,} one-step transitions, '
          f'one-step agreement {direct:.7f}, whole-output changes {changed_edges/adjacent.size:.7f}')


def simulate(n, trials, seed, times=(0.02, 0.1, 0.5, 1, 2, 4)):
    rng = Random(seed)
    ticks = [int(c*n*(n-1)) for c in times]
    fractions = [[] for _ in ticks]
    for _ in range(trials):
        orders = [rng.sample(range(n), n) for _ in range(2*n)]
        initial, _ = matches(orders[:n], [inverse(row) for row in orders[n:]])
        previous = 0
        for h, stop in enumerate(ticks):
            for _ in range(previous, stop):
                order = orders[rng.randrange(2*n)]
                a = rng.randrange(n)
                b = rng.randrange(n-1)
                b += b >= a
                order[a], order[b] = order[b], order[a]
            current, _ = matches(orders[:n], [inverse(row) for row in orders[n:]])
            fractions[h].append(sum(i==j for i,j in zip(initial,current))/n)
            previous = stop
    for c, values in zip(times, fractions):
        mean = sum(values)/trials
        se = sqrt(sum((x-mean)**2 for x in values)/(trials*(trials-1)))
        print(f'n={n}  trials={trials}  c={c:g}  mean overlap {mean:.5f}  cross-trial SE {se:.5f}')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--simulate', action='store_true')
    args = parser.parse_args()
    if args.simulate:
        for n, trials in [(32, 220), (96, 150), (256, 48)]:
            simulate(n, trials, 70763+n)
    else:
        for n in (2, 3):
            check_small(n)
