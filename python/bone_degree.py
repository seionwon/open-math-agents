"""Exact multiplicities for codimension-two mean degrees of closed PL manifolds."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, gcd


def boundary(vertices):
    vertices = frozenset(vertices)
    return {vertices-{v} for v in vertices}


def polygon(vertices):
    vertices = tuple(vertices)
    return {frozenset((v, vertices[(j+1) % len(vertices)])) for j, v in enumerate(vertices)}


def join(factors):
    facets = {frozenset()}
    for factor in factors:
        facets = {a | b for a in facets for b in factor}
    return facets


def simplex_join(d, j):
    return join([boundary(range(j+1)), boundary(range(j+1, d+2))])


def polygon_join(d, n):
    h, e = divmod(d, 2)
    factors = [polygon(range(i*n, (i+1)*n)) for i in range(h)]
    if e:
        factors.append(boundary(range(h*n, h*n+2)))
    return join(factors)


def face_counts(facets, d):
    assert all(len(f)==d for f in facets)
    return len(facets), len({frozenset(s) for f in facets for s in combinations(f, d-2)})


def p_counts(d, j):
    a, b = j+1, d-j+1
    return a*b, comb(a,3)*b+comb(a,2)*comb(b,2)+a*comb(b,3)


def q_counts(d, n):
    h, e = divmod(d, 2)
    return (1+e)*n**h, ((1+e)*comb(h,2)+e*h)*n**h+(1+e)*h*n**(h-1)


def blocks(d, n):
    h = d//2
    raw = [p_counts(d, j) for j in (0,h-2,h-1,h)] + [q_counts(d,n)]
    return [(f-2, b-comb(d,2)) for f,b in raw]


def limits(d):
    h, e = divmod(d,2)
    return Fraction(3*(d-1),d-2), Fraction(2*comb(d,2), 2*comb(h,2)+e*h)


def multiplicities(d, base, ratio, min_facets=1):
    lo, hi = limits(d)
    if not lo < ratio < hi:
        raise ValueError("The target must lie strictly inside the construction interval")
    q, p = ratio.denominator, ratio.numerator
    c = comb(d,2)
    h, e = divmod(d,2)
    n = 3
    while True:
        inc = blocks(d,n)
        weights = [q*c*f-p*b for f,b in inc]
        if weights[-1]>0:
            break
        n *= 2
    assert weights[0]<0 and all(x>0 for x,_ in inc)
    f,b = base
    if e:
        if f%2 or (b-h*h*(f//2))%2:
            raise ValueError("These counts violate a closed even-manifold incidence congruence")
        beta = (b-h*h*(f//2))//2
        alpha = f//2-2*beta
    else:
        beta = b-comb(h,2)*f
        alpha = f-3*beta
    signed = [0, beta, alpha-beta, -alpha, 0]
    assert (f+sum(m*x for m,(x,_) in zip(signed,inc)),
            b+sum(m*y for m,(_,y) in zip(signed,inc))) == (0, 0)
    pos = sum(w for w in weights if w>0)
    neg = -sum(w for w in weights if w<0)
    g = gcd(pos,neg)
    zero = [neg//g if w>0 else pos//g if w<0 else 1 for w in weights]
    assert sum(m*w for m,w in zip(zero,weights)) == 0
    facet_period = sum(m*x for m,(x,_) in zip(zero,inc))
    bone_period = sum(m*y for m,(_,y) in zip(zero,inc))
    times = max((min_facets+facet_period-1)//facet_period,
                max((-a+v-1)//v for a,v in zip(signed,zero)), 1)
    mult = [a+times*v for a,v in zip(signed,zero)]
    totals = (f+sum(m*x for m,(x,_) in zip(mult,inc)),
              b+sum(m*y for m,(_,y) in zip(mult,inc)))
    assert min(mult)>=0 and totals == (times*facet_period,times*bone_period)
    assert totals[0]>=min_facets and Fraction(c*totals[0],totals[1])==ratio
    return n, mult, totals, (facet_period,bone_period)


def facet_sum(t,u):
    """Remove one facet of each complex and identify just their boundary vertices."""
    a, b = min(t,key=lambda x:tuple(sorted(x))), min(u,key=lambda x:tuple(sorted(x)))
    remap = dict(zip(sorted(b),sorted(a)))
    next_label = max(set().union(*t))+1
    for v in sorted(set().union(*u)-b):
        remap[v]=next_label
        next_label+=1
    return (t-{a}) | {frozenset(remap[v] for v in f) for f in u-{b}}


def stellar(t, face, vertex):
    assert face and all(vertex not in f for f in t) and any(face<=f for f in t)
    return {f for f in t if not face<=f} | {
        (f-{i}) | {vertex} for f in t if face<=f for i in face}


def stellar_block(t, d, j=None, n=None):
    marked=min(t,key=lambda x:tuple(sorted(x)))
    fresh=max(set().union(*t))+1
    missing=fresh
    out=stellar(t,marked,fresh)
    left=marked | {fresh}
    if j is not None:
        if j:
            members=sorted(marked)[:j]
            out=stellar(out,frozenset(members+[missing]),fresh+1)
        return out
    triangles=[]
    while len(left)>3:
        members=sorted(left-{missing})[:2]
        tri=frozenset(members+[missing])
        triangles.append((missing,members[0]))
        fresh+=1
        out=stellar(out,tri,fresh)
        left=(left-tri) | {fresh}
        missing=fresh
    if len(left)==3:
        triangles.append((missing,min(left-{missing})))
    for vertex,other in triangles:
        for _ in range(3,n):
            fresh+=1
            out=stellar(out,frozenset((vertex,other)),fresh)
            other=fresh
    return out


def torus(n, period=3):
    def label(v):
        return sum(a*period**i for i,a in enumerate(v))
    result=set()
    for base in product(range(period),repeat=n):
        for perm in permutations(range(n)):
            v=list(base)
            simplex={label(v)}
            for j in perm:
                v[j]=(v[j]+1)%period
                simplex.add(label(v))
            result.add(frozenset(simplex))
    assert len(result)==period**n*factorial(n)
    return result


def verify():
    direct = 0
    for d in range(4,11):
        for j in range(d//2+1):
            assert face_counts(simplex_join(d,j),d)==p_counts(d,j)
            direct+=1
        for n in (3,4,5):
            if n**(d//2)>6000:
                continue
            assert face_counts(polygon_join(d,n),d)==q_counts(d,n)
            direct+=1
    stellar_cases=0
    for d in range(4,9):
        base=boundary(range(d+1))
        f,b=face_counts(base,d)
        for j in range(d//2+1):
            a,c=p_counts(d,j)
            assert face_counts(stellar_block(base,d,j=j),d)==(f+a-2,b+c-comb(d,2))
            stellar_cases+=1
        for n in (3,4,5):
            a,c=q_counts(d,n)
            assert face_counts(stellar_block(base,d,n=n),d)==(f+a-2,b+c-comb(d,2))
            stellar_cases+=1
    tests=0
    for d in range(4,102):
        lower,upper=limits(d)
        for j in range(d//2+1):
            for frac in (Fraction(1,17),Fraction(1,2),Fraction(7,8),Fraction(31,32)):
                multiplicities(d,p_counts(d,j),lower+(upper-lower)*frac,100000)
                tests+=1
    for dim in (3,4):
        d=dim+1;t=torus(dim)
        base=face_counts(t,d)
        ridges=Counter(frozenset(s) for f in t for s in combinations(f,d-1))
        assert set(ridges.values())=={2}
        for shape in (simplex_join(d,d//2),polygon_join(d,4)):
            x,y=face_counts(shape,d)
            assert face_counts(facet_sum(t,shape),d)==(base[0]+x-2,base[1]+y-comb(d,2))
        a,c=q_counts(d,5)
        assert face_counts(stellar_block(t,d,n=5),d)==(base[0]+a-2,base[1]+c-comb(d,2))
        stellar_cases+=1
        ratio=sum(limits(d),Fraction())/2
        n,m,totals,period=multiplicities(d,base,ratio,100000)
        print("Torus dimension",dim,"base",base,"target",ratio,"polygon size",n,
              "block multiplicities",m,"result",totals,"period",period)
    print("Direct facet counts",direct,"integer realization certificates",tests,
          "actual connected sums verified",4,"stellar replacements",stellar_cases)

if __name__=="__main__":
    verify()
