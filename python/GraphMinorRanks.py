"""Proper minor counts of the three graphs from MathOverflow 178234.

Install pynauty 2.8.8.1 in an isolated Python environment for canonical labeling.
Graphs are unlabeled, undirected and simple. The empty graph is included.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import pynauty


def graph(n, edges):
    rows = [0] * n
    for a, b in edges:
        if a != b:
            rows[a] |= 1 << b
            rows[b] |= 1 << a
    return tuple(rows)


def edges(g):
    return ((i, j) for i, j in combinations(range(len(g)), 2) if g[i] & (1 << j))


@lru_cache(maxsize=16384)
def certificate(g):
    n = len(g)
    if not n:
        return (0, b'')
    adj = {i: [j for j in range(n) if row & (1 << j)] for i, row in enumerate(g)}
    return n, pynauty.certificate(pynauty.Graph(n, adjacency_dict=adj))


def successors(g, operations):
    n = len(g)
    if 'v' in operations:
        for removed in range(n):
            yield graph(n - 1, ((i - (i > removed), j - (j > removed))
                    for i, j in edges(g) if removed not in (i, j)))
    for a, b in edges(g):
        if 'e' in operations:
            changed = list(g)
            changed[a] ^= 1 << b
            changed[b] ^= 1 << a
            yield tuple(changed)
        if 'c' in operations:
            quotient = [a if v == b else v - (v > b) for v in range(n)]
            yield graph(n - 1, ((quotient[i], quotient[j]) for i, j in edges(g)))


def closure(starts, operations):
    todo = list(starts)
    found = {certificate(g): g for g in todo}
    while todo:
        g = todo.pop()
        for child in successors(g, operations):
            key = certificate(child)
            if key not in found:
                found[key] = child
                todo.append(child)
    return found


def report(name, g):
    minors = closure([g], 'vec')
    quotients = closure([g], 'c')
    # Every minor is an ordinary subgraph of a quotient: contract a spanning
    # tree in each branch set, then delete any unwanted vertices and edges.
    assert closure(quotients.values(), 've').keys() == minors.keys()
    counts = Counter(len(h) for h in minors.values())
    print(name, 'by vertex count:', [counts[i] for i in range(len(g) + 1)],
          'proper:', len(minors) - 1, flush=True)
    return minors


if __name__ == '__main__':
    k5 = graph(5, combinations(range(5), 2))
    k33 = graph(6, ((i, j) for i in range(3) for j in range(3, 6)))
    petersen = graph(10, (edge for i in range(5) for edge in
                     [(i, (i + 1) % 5), (5 + i, 5 + (i + 2) % 5), (i, i + 5)]))
    first = report('K5', k5)
    second = report('K3,3', k33)
    third = report('Petersen', petersen)
    assert len(first) == 53 and not (first.keys() <= second.keys())
    assert not (second.keys() <= first.keys()) and (first.keys() | second.keys()) <= third.keys()
