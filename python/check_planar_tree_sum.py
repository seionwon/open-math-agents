"""Independent exact checks for the prescribed spanning-tree construction."""
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import combinations
from math import prod
from random import Random
from PlanarTreeSum import Graph, aggregate_count, bead_options, block, cofactor_mod
from PlanarTreeSum import decode_at, encode, plan, primes, synthesize, transform


def minor_count(graph, grounded=None):
    """Exact rational Schur complement for an arbitrary grounded Laplacian minor.

    One grounded vertex gives the tree count. Two distinct grounded vertices
    give the number of two-component forests separating those vertices.
    """
    if not graph.n:
        return 0
    roots = frozenset((graph.n-1,)) if grounded is None else frozenset(grounded)
    live = set(range(graph.n))-roots
    rows = {i:{} for i in live}
    diag = {i:0 for i in live}
    for i,j in graph.edges:
        if i in live:
            diag[i] += 1
        if j in live:
            diag[j] += 1
        if i in live and j in live:
            rows[i][j] = rows[j][i] = -1
    heap = [(len(rows[i]),i) for i in live]
    heapify(heap)
    determinant = Fraction(1)
    while heap:
        degree,k = heappop(heap)
        if k not in rows or degree!=len(rows[k]):
            continue
        pivot = diag.pop(k)
        if pivot==0:
            return 0
        determinant *= pivot
        nbr = list(rows.pop(k).items())
        for a,(i,wi) in enumerate(nbr):
            del rows[i][k]
            scale = Fraction(wi,pivot)
            diag[i] -= scale*wi
            for j,wj in nbr[a+1:]:
                value = rows[i].get(j,0)-scale*wj
                rows[i][j] = rows[j][i] = value
            heappush(heap,(len(rows[i]),i))
    assert determinant.denominator==1
    return determinant.numerator


def small_graphs():
    for n in range(5):
        edges = tuple(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            yield Graph(n,tuple(e for i,e in enumerate(edges) if mask>>i&1))


def test():
    graphs = list(small_graphs())
    ns = [minor_count(g) for g in graphs]
    runs = 0
    for a,ca in zip(graphs,ns):
        for b,cb in zip(graphs,ns):
            target = ca+cb
            assert aggregate_count(a,b)==target
            answer = transform(encode(a)+encode(b))
            if target<3:
                assert answer==""
            else:
                g,end = decode_at(answer,0)
                assert end==len(answer) and minor_count(g)==target
                runs += 1
    print(f"{len(graphs)**2} ordered input pairs, {runs} above the target threshold.")
    blocks_checked = 0
    for p in primes():
        if p>110:
            break
        if p<=5 or p%12!=5:
            continue
        residues=set()
        for bead in bead_options(p):
            g,u,v = block(bead)
            assert minor_count(g)==p
            assert (0 if u==v else minor_count(g,(u,v))) == bead.forests
            residues.add(bead.forests%p)
            blocks_checked += 1
        assert len(residues)==p
    print(f"{blocks_checked} bead/terminal choices verified by separate Laplacian minors.")
    rng = Random(415994)
    targets = [3,4,339,340,341,9999,22669,22670,22671,10**6,10**12,10**20]
    targets += [rng.randrange(3,10**10) for _ in range(40)]
    targets += [2**b+7 for b in (64,100,128,192,256,400)]
    for target in targets:
        g = synthesize(target)
        assert minor_count(g)==target
        if target.bit_length()>=64:
            beads,k=plan(target)
            print(f"{target.bit_length()} bits: {len(beads)} beads, clasp {k}, {g.n} vertices, {len(g.edges)} edges")
    print(f"{len(targets)} output graphs independently checked, up to {max(targets).bit_length()} bits.")


if __name__ == "__main__":
    test()
