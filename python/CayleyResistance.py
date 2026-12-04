"""Free resistance of a regular tree times a finite fiber. Finite checks use SciPy."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from itertools import permutations
from math import sqrt

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve


def tree_ball(degree, radius):
    """Nonrepeating paths in an edge-colored regular tree; the root is ()."""
    levels = [[()]]
    for _ in range(radius):
        levels.append([word + (i,) for word in levels[-1] for i in range(degree)
                       if not word or i != word[-1]])
    return levels


def distance(a, b):
    common = 0
    while common < min(len(a), len(b)) and a[common] == b[common]:
        common += 1
    return len(a) + len(b) - 2 * common


def cycle_edges(size):
    if size < 2:
        raise ValueError("choose a fiber with at least two vertices")
    return [(0, 1)] if size == 2 else [(a, (a + 1) % size) for a in range(size)]


def fiber_data(size, edges):
    lap = np.zeros((size, size))
    adjacent = [[] for _ in range(size)]
    for a, b in edges:
        lap[a, a] += 1
        lap[b, b] += 1
        lap[a, b] -= 1
        lap[b, a] -= 1
        adjacent[a].append(b)
        adjacent[b].append(a)
    distances = {0: 0}
    queue = deque([0])
    while queue:
        a = queue.popleft()
        for b in adjacent[a]:
            if b not in distances:
                distances[b] = distances[a] + 1
                queue.append(b)
    if len(distances) != size:
        raise ValueError("fiber must be connected")
    eigenvalues, eigenvectors = np.linalg.eigh(lap)
    return distances, eigenvalues, eigenvectors


def finite_resistance(degree, size, edges, radius, x, y, word_ball=True):
    """Ground at y and solve Kirchhoff's equations on the actual finite graph."""
    distances, _, _ = fiber_data(size, edges)
    levels = tree_ball(degree, radius)
    vertices = [(w, a) for level in levels for w in level for a in range(size)
                if not word_ball or len(w) + distances[a] <= radius]
    index = {v: i for i, v in enumerate(vertices)}
    if x == y or x not in index or y not in index:
        raise ValueError("choose two distinct terminals present in this ball")
    rows, cols, data = [], [], []
    def add(v, w):
        if v not in index or w not in index:
            return
        a, b = index[v], index[w]
        rows.extend((a, b, a, b))
        cols.extend((a, b, b, a))
        data.extend((1., 1., -1., -1.))
    for level in levels:
        for w in level:
            if w:
                for a in range(size):
                    add((w, a), (w[:-1], a))
            for a, b in edges:
                add((w, a), (w, b))
    n = len(vertices)
    lap = coo_matrix((data, (rows, cols)), shape=(n, n)).tocsr()
    keep = np.arange(n) != index[y]
    source = np.zeros(n)
    source[index[x]] = 1
    voltage = spsolve(lap[keep][:, keep], source[keep])
    return float(source[keep] @ voltage)


def kernel(q, eigenvalue):
    s = q + 1 + eigenvalue
    z = 2 / (s + sqrt(s*s - 4*q))
    return z, 1 / (s - (q+1)*z)


def infinite_and_cylinder_bounds(degree, size, edges, x, y, radius):
    """Limit and lower/upper bounds for the finite cylinder's excess resistance."""
    q = degree - 1
    u, a = x
    v, b = y
    first_shell = max(1, len(u), len(v))
    if radius < first_shell:
        raise ValueError("the comparison shell must already contain the terminals")
    _, eigenvalues, vectors = fiber_data(size, edges)
    shell = tree_ball(degree, first_shell)[-1]
    limit = distance(u, v) / size
    lower = upper = 0.
    for j, lam in enumerate(eigenvalues[1:], 1):
        z, normalization = kernel(q, lam)
        ca, cb = vectors[a, j], vectors[b, j]
        limit += normalization * (ca*ca + cb*cb - 2*ca*cb*(z**distance(u, v)))
        boundary_square = sum((normalization * (ca*z**distance(w,u) -
                                                 cb*z**distance(w,v)))**2 for w in shell)
        scaled = q * (1-z) * boundary_square * (q*z*z)**(radius-first_shell)
        lower += scaled
        upper += scaled * (1 + q*(1-z)/lam)
    return limit, lower, upper


def vertical_prism(q, radius):
    """Exact resistance of the central fiber edge in a word ball of T_(q+1) × K2."""
    if q < 1 or radius < 1:
        raise ValueError("choose q,radius at least one")
    ratio = Fraction(1)
    for _ in range(radius - 1):
        ratio = 1 / (q + 3 - q * ratio)
    return 2 / (q + 3 - (q + 1) * ratio)


def cyclic_completion(rank, length):
    """Finite permutations agreeing with free generators along every short word."""
    alphabet = tuple(range(1, rank+1)) + tuple(range(-rank, 0))
    words = [()]
    frontier = [()]
    for _ in range(length):
        frontier = [w+(i,) for w in frontier for i in alphabet if not w or w[-1] != -i]
        words.extend(frontier)
    indices = {w: i for i, w in enumerate(words)}
    generators = {}
    for s in range(1, rank+1):
        forward = {}
        for u, w in enumerate(words):
            target = w[:-1] if w and w[-1] == -s else w+(s,)
            if target in indices:
                forward[u] = indices[target]
        # Each partially defined s-line in the free word ball is a finite path.
        # Close its two ends to make a permutation, equivariantly in the labels.
        starts = set(range(len(words))) - set(forward.values())
        for start in starts:
            v = start
            while v in forward:
                v = forward[v]
            forward[v] = start
        assert len(set(forward.values())) == len(words)
        generators[s] = forward
        generators[-s] = {v: u for u, v in forward.items()}
    for w in words:
        state = 0
        for letter in w:
            state = generators[letter][state]
        assert state == indices[w]
    return words, generators


def check():
    cases = 0
    for degree in (2, 3, 4):
        for size in (2, 3, 4, 5):
            edges = cycle_edges(size)
            for x, y in [(((), 0), ((), 1)), (((), 0), ((0,), 0)),
                         (((0,), 1), ((1,), 0))]:
                radius = 4
                limit, lower, upper = infinite_and_cylinder_bounds(degree,size,edges,x,y,radius)
                finite = finite_resistance(degree,size,edges,radius,x,y,False)
                word = finite_resistance(degree,size,edges,radius,x,y)
                inner = radius - size//2
                _, _, word_upper = infinite_and_cylinder_bounds(degree,size,edges,x,y,inner)
                assert lower-2e-11 <= finite-limit <= upper+2e-11
                assert lower-2e-11 <= word-limit <= word_upper+2e-11
                assert finite <= word+2e-11
                cases += 1
        for radius in range(1,7):
            measured = finite_resistance(degree,2,cycle_edges(2),radius,((),0),((),1))
            assert abs(measured - float(vertical_prism(degree-1,radius))) < 2e-12
    for rank, length in ((2,5), (3,3)):
        words, gens = cyclic_completion(rank, length)
        idx = {w:i for i,w in enumerate(words)}
        for sigma in permutations(range(1,rank+1)):
            def reletter(s):
                return (1 if s > 0 else -1) * sigma[abs(s)-1]
            perm = [idx[tuple(reletter(s) for s in w)] for w in words]
            for s in range(1,rank+1):
                assert all(perm[gens[s][v]] == gens[reletter(s)][perm[v]] for v in range(len(words)))
    print(f"{cases} independent finite network comparisons, 18 exact prism values, and finite-quotient symmetry checks passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--prism", nargs=2, type=int, metavar=("Q","R"))
    args = parser.parse_args()
    if args.check:
        check()
    if args.prism:
        q,r = args.prism
        z,c = kernel(q,2)
        print("exact finite resistance:", vertical_prism(q,r))
        print("limit:",2*c,"exponential base:",q*z*z)
    if not args.check and not args.prism:
        parser.error("choose --check or --prism Q R")
