"""Census of smallest odd-regular simple graphs without a perfect matching.

Every block of a graph at Wallis's minimum order is a clique of size k+2
with a disjoint union of paths and cycles deleted. The center is adjacent
to all degree-two vertices of the deleted graph.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod


def count_blocks(k, ports):
    """Unlabelled path/cycle types with exactly this many center neighbors."""
    path_count = (k + 2 - ports) // 2
    coeff = [1] + [0] * ports
    for cycle_or_part in [*range(1, path_count + 1), *range(3, ports + 1)]:
        for n in range(cycle_or_part, ports + 1):
            coeff[n] += coeff[n - cycle_or_part]
    return coeff[ports]


def count_graphs(k):
    """Coefficient of the three-element multiset cycle index."""
    if k < 3 or k % 2 == 0:
        raise ValueError("The regular degree must be odd and at least three")
    counts = {r: count_blocks(k, r) for r in range(1, k - 1, 2)}
    ident = sum(
        v * w * counts.get(k - i - j, 0)
        for i, v in counts.items()
        for j, w in counts.items()
    )
    transposition = sum(v * counts.get(k - 2 * i, 0) for i, v in counts.items())
    rotation = counts.get(k // 3, 0) if k % 3 == 0 else 0
    numerator = ident + 3 * transposition + 2 * rotation
    assert numerator % 6 == 0
    return numerator // 6


def partitions(total, low=1):
    if total == 0:
        yield ()
    for first in range(low, total + 1):
        for tail in partitions(total - first, first):
            yield (first, *tail)


def block_types(k, r):
    """Return pairs of path vertex counts and cycle vertex counts."""
    paths = (k + 2 - r) // 2
    for internals in range(r + 1):
        for lengths in partitions(internals):
            if len(lengths) > paths:
                continue
            sizes = (2,) * (paths - len(lengths)) + tuple(x + 2 for x in lengths)
            for cycles in partitions(r - internals, 3):
                yield sizes, cycles


def ports(block):
    paths, cycles = block
    return sum(s - 2 for s in paths) + sum(cycles)


def automorphisms(block):
    paths, cycles = block
    return prod(2**n * factorial(n) for n in Counter(paths).values()) * prod(
        (2 * s) ** n * factorial(n) for s, n in Counter(cycles).items()
    )


def graph_of(k, triple):
    n = 3 * (k + 2) + 1
    adjacency = [set() for _ in range(n)]
    offset = 1
    for paths, cycles in triple:
        vertices = range(offset, offset + k + 2)
        for v in vertices:
            adjacency[v] = set(vertices) - {v}
        for is_cycle, lengths in ((False, paths), (True, cycles)):
            for length in lengths:
                start = offset
                for v in range(start, start + length - 1):
                    adjacency[v].remove(v + 1)
                    adjacency[v + 1].remove(v)
                if is_cycle:
                    adjacency[start].remove(start + length - 1)
                    adjacency[start + length - 1].remove(start)
                    attached = range(start, start + length)
                else:
                    attached = range(start + 1, start + length - 1)
                for v in attached:
                    adjacency[v].add(0)
                    adjacency[0].add(v)
                offset += length
    assert offset == n and all(len(row) == k for row in adjacency)
    return adjacency


def check_witness(k, adjacency):
    unseen = set(range(1, len(adjacency)))
    components = []
    while unseen:
        todo = [unseen.pop()]
        size = 0
        while todo:
            x = todo.pop()
            size += 1
            new = unseen.intersection(adjacency[x])
            unseen.difference_update(new)
            todo.extend(new)
        components.append(size)
    assert components == [k + 2] * 3
    assert all(
        x not in row and all(x in adjacency[y] for y in row)
        for x, row in enumerate(adjacency)
    )


def labeled_by_components(k):
    """Independent labelled count using exponential generating functions.

    A path on s specified vertices has s!/2 labellings, an unoriented cycle
    has (s-1)!/2. Count exactly h paths, and then any cycles.
    """
    weights = {}
    for r in range(1, k - 1, 2):
        h = (k + 2 - r) // 2
        path = [Fraction(1)] + [Fraction(0)] * r
        # h unordered paths; independently choose each one's interior size.
        for _ in range(h):
            path = [sum(path[: t + 1], Fraction(0)) / 2 for t in range(r + 1)]
        path = [x / factorial(h) for x in path]
        # Cycle EGF exp(sum_{s>=3} t^s/(2s)).
        cycle = [Fraction(1)]
        for t in range(1, r + 1):
            cycle.append(
                sum((cycle[t - s] / 2 for s in range(3, t + 1)), Fraction(0)) / t
            )
        weights[r] = sum((path[i] * cycle[r - i] for i in range(r + 1)), Fraction(0))
    weight = sum(
        (
            a * b * weights.get(k - i - j, 0)
            for i, a in weights.items()
            for j, b in weights.items()
        ),
        Fraction(0),
    )
    total = factorial(3 * (k + 2) + 1) * weight / 6
    assert total.denominator == 1
    return total.numerator


def verify(k):
    pool = []
    for r in range(1, k - 1, 2):
        types = list(block_types(k, r))
        assert len(types) == count_blocks(k, r)
        pool.extend(types)
    classes = labeled = 0
    for triple in combinations_with_replacement(pool, 3):
        if sum(map(ports, triple)) != k:
            continue
        check_witness(k, graph_of(k, triple))
        classes += 1
        groupsize = prod(map(automorphisms, triple))
        groupsize *= prod(factorial(n) for n in Counter(triple).values())
        count, rem = divmod(factorial(3 * k + 7), groupsize)
        assert rem == 0
        labeled += count
    assert classes == count_graphs(k) and labeled == labeled_by_components(k)
    return classes, labeled


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-degree", type=int, default=31)
    parser.add_argument("--verify-through", type=int, default=13)
    args = parser.parse_args()
    print("degree,order,isomorphism_classes,labeled_graphs")
    for k in range(3, args.max_degree + 1, 2):
        if k <= args.verify_through:
            verify(k)
        print(k, 3 * k + 7, count_graphs(k), labeled_by_components(k), sep=",")
