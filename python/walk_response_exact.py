"""Exact first-exit response checks. Requires only Python's standard library."""
from fractions import Fraction as Q
from math import comb
from random import Random
from walk_verify_linear import bareiss

def solve(a,b):
    n=len(a);w=[[Q(x) for x in row]+[Q(v)] for row,v in zip(a,b)]
    for k in range(n):
        p=next(j for j in range(k,n) if w[j][k])
        w[p],w[k]=w[k],w[p]
        d=w[k][k]
        w[k]=[x/d for x in w[k]]
        for j in range(n):
            if j!=k:
                v=w[j][k]
                w[j]=[x-v*y for x,y in zip(w[j],w[k])]
    return [row[-1] for row in w]

def row(weights,n):
    m=max(weights);total=sum(weights.values());sites=list(range(1-n,n))
    a=[[total*(x==y)-weights.get(y-x,0) for y in sites] for x in sites]
    b=[sum(v*((x+k>=n)-(x+k<=-n)) for k,v in weights.items()) for x in sites]
    h=solve(a,b)
    g=solve(list(map(list,zip(*a))),[total*(x==0) for x in sites])
    def reflected(z):
        if z>=n:return 1
        if z<=-n:return -1
        return -h[-z+n-1]
    c=[Q(n,2)*sum(g[t]*(reflected(x+j)-reflected(x-j)) for t,x in enumerate(sites)) for j in range(1,m+1)]
    bias=sum(x*(weights[j]-weights[-j])/total for j,x in enumerate(c,1))
    assert bias==n*h[n-1]
    replaced=[r[:n-1]+[v]+r[n:] for r,v in zip(a,b)]
    assert bareiss(a)*bias==n*bareiss(replaced)
    return c,g

def B(j):
    return comb(j+1,3) if j>=2 else 0

def kernel(n,j):
    return n*n*j-B(j)+2*B(j-n)-B(j-2*n)

def check():
    rng=Random(195198);cases=0
    for m in range(2,51):
        mat=[list(range(1,m+1))]+[[kernel(n,j) for j in range(1,m+1)] for n in range(1,m)]
        assert bareiss(mat)==(-1)**(m-1)*2**(m-2)
        if m>10:continue
        steps=[j for j in range(-m,m+1) if j]
        for weights in [{j:int(abs(j)==1) for j in steps}]+[{j:rng.randrange(1,50) for j in steps} for _ in range(3)]:
            for n in range(1,m):
                c,g=row(weights,n);cases+=1
                if weights[m]==0:
                    assert g==[n-abs(x) for x in range(1-n,n)]
                    assert c==mat[n]
    print('49 exact determinants; 180 exact Dirichlet/inverse/Cramer comparisons' if cases==180 else str(cases))
    assert cases==180

if __name__=='__main__':check()
