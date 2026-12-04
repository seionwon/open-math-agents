"""Generate and independently check bouquet rotations with prescribed dual chromatic number."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, permutations
from math import comb


def cycles(succ):
    result, labels = [], [-1]*len(succ)
    for first in range(len(succ)):
        if labels[first] >= 0:
            continue
        one = []
        v = first
        while labels[v] == -1:
            labels[v] = len(result)
            one.append(v)
            v = succ[v]
        assert v == first
        result.append(one)
    return result, labels


def spectrum(m, g):
    """Finite proper chromatic numbers. Higher genera can also have looped duals."""
    if m < 0 or g < 0 or 2*g > m:
        return []
    if m == 0:
        return [1]
    faces = m+1-2*g
    return [k for k in range(2, faces+1) if comb(k-1,2) <= 2*g]


def edge_pairs(edges):
    """Partition a connected even-size edge list into touching pairs."""
    if not edges:
        return []
    adj = defaultdict(list)
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i))
        adj[v].append((u,i))
    r = edges[0][0]
    parent_edge = {r: None}
    order = [r]
    for v in order:
        for w,i in adj[v]:
            if w not in parent_edge:
                parent_edge[w] = (v,i)
                order.append(w)
    if len(order) != len(adj) or len(edges)%2:
        raise ValueError('a connected even cotree is required')
    tree_indices = {entry[1] for entry in parent_edge.values() if entry}
    bins = {v: [] for v in order}
    for i,(u,v) in enumerate(edges):
        if i not in tree_indices:
            bins[u].append(i)
    pairs = []
    for v in reversed(order):
        pending = bins[v]
        if v != r:
            parent,idx = parent_edge[v]
            if len(pending)%2:
                pending.append(idx)
            else:
                bins[parent].append(idx)
        assert len(pending)%2 == 0
        for a,b in zip(pending[::2],pending[1::2]):
            tip = lambda i: edges[i][1] if edges[i][0] == v else edges[i][0]
            pairs.append((v,tip(a),tip(b)))
    return pairs


def rotation(m, g, k):
    """Return a cyclic order at the bouquet vertex. Dart 2i is paired with 2i+1."""
    if k not in spectrum(m,g):
        raise ValueError('this finite chromatic number is unattainable')
    if m == 0:
        return []
    vertices = m+1-2*g
    incident = [[] for _ in range(vertices)]
    rot = []
    for w in range(1,vertices):
        d=len(rot)
        incident[0].append(d)
        incident[w].append(d+1)
        rot.extend([0,0])
    for darts in incident:
        for i,d in enumerate(darts):
            rot[d] = darts[(i+1)%len(darts)]
    cotree = list(combinations(range(1,k),2))
    extras = 2*g-len(cotree)
    cotree += ([(0,1)] if k == 2 else [(1,2)]) * extras

    def insert(u,v,a,b):
        d=len(rot)
        rot.extend([rot[a],rot[b]])
        rot[a],rot[b] = d,d+1
        incident[u].append(d)
        incident[v].append(d+1)

    def faces():
        return cycles([rot[i^1] for i in range(len(rot))])
    for v,a,b in edge_pairs(cotree):
        insert(v,a,incident[v][0],incident[a][0])
        boundary,labels=faces()
        assert len(boundary) == 2
        corner_b=incident[b][0]
        corner_v=next(d for d in incident[v] if labels[d^1] != labels[corner_b^1])
        insert(v,b,corner_v,corner_b)
    boundary,_=faces()
    assert len(boundary) == 1 and len(rot) == 2*m
    return boundary[0]


def dual_graph(order):
    if not order:
        return 0, [set()], False
    if sorted(order) != list(range(len(order))) or len(order)%2:
        raise ValueError('expected a cyclic order on dart labels 0,...,2m-1')
    rot=[0]*len(order)
    for i,d in enumerate(order):
        rot[d]=order[(i+1)%len(order)]
    faces,which=cycles([rot[d^1] for d in range(len(rot))])
    adj=[set() for _ in faces]
    for d in range(0,len(order),2):
        a,b=which[d],which[d+1]
        adj[a].add(b)
        adj[b].add(a)
    return (1+len(order)//2-len(faces))//2,adj,any(i in s for i,s in enumerate(adj))


def chromatic(adj):
    if any(i in s for i,s in enumerate(adj)):
        return 0
    colors=[-1]*len(adj)
    def go(left, used, bound):
        if not left: return True
        options={i:{colors[j] for j in adj[i] if colors[j]>=0} for i in left}
        v=max(left,key=lambda i:(len(options[i]),len(adj[i])))
        for c in range(min(used+1,bound)):
            if c not in options[v]:
                colors[v]=c
                if go(left-{v},max(used,c+1),bound):return True
        colors[v]=-1
        return False
    for bound in range(1,len(adj)+1):
        if go(set(range(len(adj))),0,bound):return bound
    raise AssertionError('finite loopless graph has no computed coloring')


def check():
    samples=0
    for m in range(36):
        for g in range(m//2+1):
            for k in spectrum(m,g):
                order=rotation(m,g,k)
                genus,adj,looped=dual_graph(order)
                assert (genus,looped,chromatic(adj)) == (g,False,k)
                samples+=1
    total=0
    for m in range(1,5):
        seen=defaultdict(set)
        for rest in permutations(range(1,2*m)):
            g,adj,looped=dual_graph((0,)+rest)
            seen[g].add(0 if looped else chromatic(adj))
            total+=1
        for g,colors in seen.items():
            assert colors == set(spectrum(m,g)) | ({0} if g>0 else set())
    print(f'{samples} constructed witnesses through 35 loops; {total} rotations exhaustively checked through four loops')


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('parameters',nargs='*',type=int,metavar='INTEGER')
    args=parser.parse_args()
    if args.check: check()
    if args.parameters:
        if len(args.parameters) not in (2,3):parser.error('give m,g and optionally k')
        m,g=args.parameters[:2]
        print('finite spectrum:',spectrum(m,g))
        if len(args.parameters)==3:
            print('verified dart order:',rotation(m,g,args.parameters[2]))
    if not args.check and not args.parameters:parser.error('give parameters or --check')
