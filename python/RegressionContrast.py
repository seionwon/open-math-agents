"""Exact rational two-intercept, one-slope least squares by a line arrangement.

The sweep sorts O(n^2) rational crossings, and makes O(n^2) prefix updates.
A returned subset and its complement are labels for the two fitted intercepts.
Pass --verify to compare with exhaustive least squares, including degeneracies.
"""
from fractions import Fraction as Q
from itertools import groupby
from random import Random


def moment(x, y):
    return (1, x, y, x*x, x*y, y*y)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def subtract(a, b):
    return tuple(x-y for x, y in zip(a, b))


ZERO = (0,)*6


def centered(s):
    n, x, y, xx, xy, yy = s
    if not n:
        return (0, 0, 0)
    return xx-Q(x*x, n), xy-Q(x*y, n), yy-Q(y*y, n)


def pooled_fit(left, total):
    xx, xy, yy = add(centered(left), centered(subtract(total, left)))
    return yy-Q(xy*xy, xx) if xx else yy


def fit(x, y):
    if len(x) != len(y):
        raise ValueError("Lengths differ")
    x, y = tuple(map(Q,x)), tuple(map(Q,y))
    n = len(x)
    stat = [moment(xi,yi) for xi,yi in zip(x,y)]
    crossings = []
    for i in range(n):
        for j in range(i):
            if x[i] != x[j]:
                b = (y[i]-y[j])/(x[i]-x[j])
                crossings.append((b, y[i]-b*x[i], i, j))
    crossings.sort()
    order = sorted(range(n), key=lambda i:(x[i], y[i], i))
    position = [0]*n
    prefix = [ZERO]
    for k,i in enumerate(order):
        position[i] = k
        prefix.append(add(prefix[-1],stat[i]))
    total = prefix[-1]
    null = pooled_fit(ZERO,total)
    best, split, slope = null, 0, None
    updates = 0
    for k in range(1,n):
        rss = pooled_fit(prefix[k],total)
        if rss < best:
            best, split = rss, k
        updates += 1

    for (b,_), collisions in groupby(crossings, key=lambda e:e[:2]):
        first, last = n, -1
        for _,_,i,j in collisions:
            first = min(first, position[i], position[j])
            last = max(last, position[i], position[j])
        ordered = sorted(order[first:last+1],key=lambda i:(-x[i],i))
        order[first:last+1] = ordered
        for k,i in enumerate(ordered,start=first):
            position[i] = k
            prefix[k+1] = add(prefix[k],stat[i])
            if k < last:
                rss = pooled_fit(prefix[k+1],total)
                if rss < best:
                    best, split, slope = rss, k+1, b
                updates += 1

    if slope is None:
        order = sorted(range(n), key=lambda i:(x[i],y[i],i))
    else:
        order = sorted(range(n), key=lambda i:(y[i]-slope*x[i],-x[i],i))
    return best, null, tuple(sorted(order[:split])), updates


def verify():
    rng = Random(132786)
    checked = 0
    largest = 0
    for n in range(11):
        for seed in range(28):
            x = [rng.randrange(-3,4) for _ in range(n)]
            y = [rng.randrange(-4,5) for _ in range(n)]
            if seed % 7 == 0:
                x = [1]*n
            elif seed % 7 == 1:
                y = [2*x[i]-4 for i in range(n)]
            elif seed % 7 == 2:
                y = [abs(xi) for xi in x]
            elif seed % 7 == 3:
                x = [Q(xi, rng.randrange(1,5)) for xi in x]
                y = [Q(yi, rng.randrange(1,5)) for yi in y]
            best, null, witness, updates = fit(x,y)
            stat = [moment(xi,yi) for xi,yi in zip(x,y)]
            sums = [ZERO]
            for s in stat:
                sums.extend([add(v,s) for v in sums])
            total = sums[-1]
            assert best == min(pooled_fit(s,total) for s in sums)
            assert best == pooled_fit(sums[sum(1 << i for i in witness)],total)
            assert null == pooled_fit(ZERO,total)
            assert updates <= max(0,n-1)+n*(n-1)//2
            checked += 1
            largest=max(largest,updates)
    print(f"{checked} exact datasets, n=0..10. Every optimum and returned witness agrees with exhaustive search.")
    print(f"Largest observed prefix update count: {largest}.")
    x=[-3,-2,-1,0,1,2,3,4]
    y=[-1,1,-1,4,3,7,5,8]
    best, null, s, updates = fit(x,y)
    print(f"Example: best RSS {best}, null RSS {null}, ratio {best/null}, zero-based first group {s}, {updates} updates.")


if __name__ == "__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify",action="store_true")
    args=p.parse_args()
    if args.verify:
        verify()
    else:
        p.print_help()
