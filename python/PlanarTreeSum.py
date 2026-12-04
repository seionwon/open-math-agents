"""Add spanning-tree counts of two simple graphs and produce a simple planar graph.

The two counts are computed only modulo small primes. Only their sum is
reconstructed. Graphs have vertices 0,...,n-1 and undirected edges. The
Boolean-string transformer uses the adjacency encoding of MO 415994.
"""
from dataclasses import dataclass
from itertools import count
from math import isqrt


@dataclass(frozen=True)
class Graph:
    n: int
    edges: tuple

    def __post_init__(self):
        if self.n < 0 or any(not 0 <= i < j < self.n for i,j in self.edges):
            raise ValueError("Edges must join two ordered, distinct vertices in range.")
        if len(set(self.edges)) != len(self.edges):
            raise ValueError("Duplicate edge.")


def edge(u,v):
    return (u,v) if u<v else (v,u)


def primes():
    for q in count(2):
        if all(q%d for d in range(2,isqrt(q)+1)):
            yield q


def cofactor_mod(graph, prime):
    """Grounded Laplacian determinant over the prime field, with row pivoting."""
    if graph.n == 0:
        return 0
    n = graph.n-1
    matrix = [[0]*n for _ in range(n)]
    for i,j in graph.edges:
        matrix[i][i] += 1
        if j<n:
            matrix[j][j] += 1
            matrix[i][j] -= 1
            matrix[j][i] -= 1
    det = 1
    for k in range(n):
        pivot = next((i for i in range(k,n) if matrix[i][k]%prime),None)
        if pivot is None:
            return 0
        if pivot != k:
            matrix[k],matrix[pivot] = matrix[pivot],matrix[k]
            det = -det
        value = matrix[k][k]%prime
        det = det*value%prime
        inv = pow(value,-1,prime)
        for i in range(k+1,n):
            mult = matrix[i][k]*inv%prime
            if mult:
                for j in range(k+1,n):
                    matrix[i][j] = (matrix[i][j]-mult*matrix[k][j])%prime
    return det%prime


def aggregate_count(left,right):
    """CRT on the per-prime sum. The individual integral cofactors are not needed."""
    bound = (1<<len(left.edges)) + (1<<len(right.edges))
    value, modulus = 0,1
    for q in primes():
        residue = (cofactor_mod(left,q)+cofactor_mod(right,q))%q
        value += modulus*((residue-value)*pow(modulus,-1,q)%q)
        modulus *= q
        if modulus > bound:
            return value


@dataclass(frozen=True)
class Bead:
    prime: int
    kind: str
    index: int
    forests: int


def bead_options(p):
    """Terminals of a cycle or a theta graph with path lengths 1,2,(p-2)/3."""
    length = (p-2)//3
    for j in range(p//2+1):
        yield Bead(p,"cycle",j,j*(p-j))
    for j in range(length+1):
        yield Bead(p,"long",j,j*(p-3*j))
        yield Bead(p,"middle",j,3*j*(length-j)+2*length+1)


def plan(target):
    if target < 3:
        raise ValueError("The specified target must be at least three.")
    product, total, chosen = 1,0,[]
    for p in primes():
        if p<=5 or p%12!=5:
            continue
        chosen.append(p)
        product *= p
        total += p
        if product*(3+total)>target:
            break
    # Remove the smallest prime which restores room for a simple closing path.
    # Removing the last one always works, including the single-prime case.
    removed = next(q for q in chosen if product//q*(3+total-q)<=target)
    chosen.remove(removed)
    product //= removed
    beads = []
    for p in chosen:
        partial = product//p
        wanted = target*pow(partial,-1,p)%p
        item = next(b for b in bead_options(p) if b.forests%p==wanted)
        beads.append(item)
    weighted = sum(product//b.prime*b.forests for b in beads)
    clasp, remainder = divmod(target-weighted,product)
    if remainder or clasp<3:
        raise ArithmeticError("The CRT and clasp-length invariants failed.")
    return beads,clasp


def block(b):
    p,j = b.prime,b.index
    if b.kind=="cycle":
        return Graph(p,tuple(edge(i,(i+1)%p) for i in range(p))),0,j
    length = (p-2)//3
    long_path = [0,*range(3,length+2),1]
    edges = [(0,1),(0,2),(1,2),*(edge(u,v) for u,v in zip(long_path,long_path[1:]))]
    return Graph(length+2,tuple(edges)),0 if b.kind=="long" else 2,long_path[j]


def synthesize(target):
    beads,clasp = plan(target)
    edges = []
    n,current = 1,0
    for b in beads:
        g,u,v = block(b)
        labels = []
        for i in range(g.n):
            if i==u:
                labels.append(current)
            else:
                labels.append(n)
                n += 1
        edges.extend(edge(labels[i],labels[j]) for i,j in g.edges)
        current = labels[v]
    path = [current,*range(n,n+clasp-1),0]
    edges.extend(edge(i,j) for i,j in zip(path,path[1:]))
    return Graph(n+clasp-1,tuple(sorted(edges)))


def add_graphs(left,right):
    return synthesize(aggregate_count(left,right))


def encode(graph):
    edges = set(graph.edges)
    return "1"*graph.n+"0"+"".join("1" if edge(i,j) in edges else "0"
        for i in range(graph.n) for j in range(graph.n))


def decode_at(bits, start):
    stop = bits.index("0",start)
    n = stop-start
    if bits[start:stop] != "1"*n:
        raise ValueError("Malformed vertex-count prefix.")
    block_end = stop+1+n*n
    matrix = bits[stop+1:block_end]
    if len(matrix)!=n*n or set(matrix)-{"0","1"}:
        raise ValueError("Malformed adjacency matrix.")
    if any(matrix[i*n+i]!="0" for i in range(n)) or any(
            matrix[i*n+j]!=matrix[j*n+i] for i in range(n) for j in range(i)):
        raise ValueError("The adjacency matrix must encode a simple graph.")
    return Graph(n,tuple((i,j) for i in range(n) for j in range(i+1,n)
                         if matrix[i*n+j]=="1")),block_end


def transform(bits):
    """Total transform on bit strings. Out-of-domain inputs map to the empty string."""
    try:
        left,offset = decode_at(bits,0)
        right,end = decode_at(bits,offset)
        if end!=len(bits):
            return ""
        return encode(add_graphs(left,right))
    except ValueError:
        return ""
