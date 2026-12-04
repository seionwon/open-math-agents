"""Build the integer bilinear polynomial for the graph 3-colouring reduction.

Input as JSON: {"vertices": 3, "edges": [[0, 1], [1, 2], [2, 0]]}.
With a named input file, emit the constant and sparse integer coefficients
of P(z,w). With no input, run exact checks on every labelled simple graph
with one to five vertices. The closed-disc exclusion uses the analytic
rounding proof in notes/polydisk-zero-hardness.txt.
"""
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path


def make_instance(n, edges):
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive integer number of vertices")
    edges = list(edges)
    if any(len(edge) != 2 or any(type(i) is not int or not 0 <= i < n for i in edge)
           for edge in edges):
        raise ValueError("Edge endpoints must be integers in range(vertices)")
    root = n
    augmented = list(edges)
    for vertex in range(n):
        connector = n + 1 + vertex
        augmented.extend([(root, connector), (connector, vertex)])
    first_auxiliary = 2 * n + 1
    triangles = [(a, b, first_auxiliary + j) for j, (a, b) in enumerate(augmented)]
    laplacian = Counter()
    for x, y, t in triangles:
        for a, b in ((x, y), (y, t), (t, x)):
            laplacian[a, a] += 1
            laplacian[b, b] += 1
            laplacian[a, b] -= 1
            laplacian[b, a] -= 1
    nonzero = {key: val for key, val in laplacian.items() if val}
    return first_auxiliary + len(triangles), triangles, nonzero


def polynomial(n, edges):
    variables, triangles, laplacian = make_instance(n, edges)
    return {"variables_per_block": variables, "constant": 90_000 * len(triangles) - 1,
            "bilinear": [[i, j, -10_000 * v] for (i, j), v in sorted(laplacian.items())]}


def check_witness(n, colours, triangles, laplacian):
    root_colour = 0
    phase = [*colours, root_colour]
    for c in colours:
        phase.append(next(k for k in range(3) if k != c and k != root_colour))
    for a, b, t in triangles:
        assert t == len(phase) and phase[a] != phase[b]
        phase.append(3 - phase[a] - phase[b])
    # Coefficients of 1, omega and omega² in zᵀ L conjugate(z).
    residue = [0, 0, 0]
    for (i, j), val in laplacian.items():
        residue[(phase[i] - phase[j]) % 3] += val
    # omega² = -1-omega. No floating-point square roots or phases.
    assert residue[1] == residue[2]
    energy = residue[0] - residue[2]
    total = 9 * len(triangles)
    assert energy == total
    radius_squared = Fraction(10_000 * total - 1, 10_000 * total)
    assert 0 < radius_squared < 1
    assert 10_000 * (total - radius_squared * energy) - 1 == 0


def self_test():
    tested = colourable = 0
    for n in range(1, 6):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask & (1 << j)]
            variables, triangles, matrix = make_instance(n, edges)
            assert len(triangles) == len(edges) + 2 * n
            assert variables == 2 * n + 1 + len(triangles)
            assert len(matrix) <= 12 * len(triangles)
            rows = Counter()
            for (i, j), val in matrix.items():
                assert matrix[j, i] == val
                rows[i] += val
            assert all(v == 0 for v in rows.values())
            # Fix one colour using global colour symmetry.
            for rest in itertools.product(range(3), repeat=n - 1):
                colours = (0, *rest)
                if all(colours[i] != colours[j] for i, j in edges):
                    check_witness(n, colours, triangles, matrix)
                    colourable += 1
                    break
            tested += 1
    return {"labelled_graphs": tested, "exact_open_disc_witnesses": colourable,
            "graphs_without_a_three_colouring": tested - colourable}


if __name__ == "__main__":
    if len(sys.argv) == 1:
        result = self_test()
    elif len(sys.argv) == 2:
        graph = json.loads(Path(sys.argv[1]).read_text())
        result = polynomial(graph["vertices"], graph["edges"])
    else:
        raise SystemExit("Usage: python3 PolydiskColoring.py [graph.json]")
    print(json.dumps(result))
