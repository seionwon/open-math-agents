"""Direct exact enumeration of all lattice polytopes at small normalized volume.

Uses rational triangulation and row Hermite normal forms (python-flint).
The dimension formulas for caps two and three include nonsimplicial classes.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial
from LatticeSimplices import counts_for_volume

def compositions(n,k):
    if k==0:
        if n==0:
            yield ()
    elif k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,k-1):
                yield (i,)+tail


def small_caps(n):
    if n==0:return (1,1,1)
    N=n+1
    s2=N//2
    s3=sum((N-3*k)//2+1 for k in range(N//3+1))-1
    a=1+s2+(n>=2)
    return (1,a,a+s3+(n>=2)+2*(n>=3)+(n>=4))


def row_forms(n,v):
    from flint import fmpz_mat
    def diagonals(n0,value):
        if n0==0:
            if value==1:yield ()
        else:
            for d in range(1,value+1):
                if value%d==0:
                    for z in diagonals(n0-1,value//d):yield (d,)+z
    for diag in diagonals(n,v):
        idx=[(i,j) for i in range(n) for j in range(i+1,n)]
        for vals in product(*(range(diag[j]) for _,j in idx)):
            A=[[diag[i] if i==j else 0 for j in range(n)] for i in range(n)]
            for (i,j),a in zip(idx,vals):A[i][j]=a
            yield fmpz_mat(A)


def exact_geometry(n,V):
    from flint import fmpz_mat
    seen=set()
    classes=[set() for _ in range(V+1)]
    def matrix(vertices,base):
        p=vertices[base[0]]
        return fmpz_mat([[vertices[j][i]-p[i] for j in base[1:]] for i in range(n)])
    for D in range(1,V+1):
        for H in row_forms(n,D):
            base=[(0,)*n]+[tuple(int(H[i,j]) for i in range(n)) for j in range(n)]
            extra=set()
            for e in range(1,V-D+1):
                for pos in compositions(D+e,n+1):
                    for neg in compositions(e,n+1):
                        if any(a*b for a,b in zip(pos,neg)):continue
                        nums=tuple(a-b for a,b in zip(pos,neg))
                        coords=tuple(sum(int(H[i,j])*nums[j+1] for j in range(n)) for i in range(n))
                        if all(a%D==0 for a in coords):extra.add(tuple(a//D for a in coords))
            for k in range(V-D+1):
                for add in combinations(sorted(extra),k):
                    vertices=tuple(sorted(base+list(add)))
                    if vertices in seen:continue
                    seen.add(vertices)
                    points=range(len(vertices))
                    normalized=0
                    extreme=True
                    independent=[]
                    for I in combinations(points,n+1):
                        B=matrix(vertices,I)
                        det=int(B.det())
                        if not det:continue
                        independent.append(I)
                        low=True
                        p=vertices[I[0]]
                        for j in points:
                            if j in I:continue
                            w=fmpz_mat(n,1,[vertices[j][i]-p[i] for i in range(n)])
                            co=[Q(str(q)) for q in B.solve(w).entries()]
                            alpha=[1-sum(co)]+co
                            if min(alpha)>=0:
                                extreme=False
                                break
                            # Lower facet after an infinitesimal generic lifting h_i=eps^i.
                            terms={i:-a for i,a in zip(I,alpha) if a}
                            terms[j]=1
                            if terms[min(terms)]<0:low=False
                        if not extreme:break
                        if low:normalized+=abs(det)
                    if not extreme or normalized>V:continue
                    assert normalized>=D
                    signatures=[]
                    for I in independent:
                        for J in permutations(I):
                            B=matrix(vertices,J)
                            _,U=B.hnf(transform=True)
                            p=vertices[J[0]]
                            Y=U*fmpz_mat([[v[i]-p[i] for v in vertices] for i in range(n)])
                            signatures.append(tuple(sorted(tuple(int(Y[i,j]) for i in range(n))
                                                           for j in points)))
                    classes[normalized].add(min(signatures))
    return [len(set().union(*classes[:v+1])) for v in range(1,V+1)]


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-dimension",type=int,default=4)
    p.add_argument("--max-volume",type=int,default=3)
    args=p.parse_args()
    if args.max_dimension<1 or args.max_volume<1:
        p.error("dimension and volume must be positive")
    for n in range(1,args.max_dimension+1):
        vals=exact_geometry(n,args.max_volume)
        assert vals[:3]==list(small_caps(n)[:args.max_volume])
        print(f"d={n}: exact class counts for normalized caps 1..{args.max_volume}: {vals}")
    for v in range(5,10):
        _,a=counts_for_volume(v,3)
        _,previous=counts_for_volume(v-1,3)
        second=a*v*(v-1)/2 + previous
        print(f"V={v}: coefficients of (d+1)^{v-1} and (d+1)^{v-2}: {a}, {second}")
