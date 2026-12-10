"""Integer coefficients of the central Cramer determinant on a cone of jump laws."""
from collections import defaultdict
from itertools import combinations
from functools import reduce
from math import gcd

def combine(x,y,sy=1):
    a=dict(x)
    for m,v in y.items():
        a[m]=a.get(m,0)+sy*v
        if not a[m]:del a[m]
    return a
def signed_sum(ls):
    r={}
    for s,d in ls:r=combine(r,d,s)
    return r
def normalize(ray):
    mult=1
    for x in ray:mult=mult*x.denominator//gcd(mult,x.denominator)
    xs=[int(x*mult) for x in ray]
    div=reduce(gcd,xs)
    return tuple(x//div for x in xs)
def det_coeffs(rays,n):
    width=len(rays[0]);rows=2*n-1;nx=width+len(rays)
    # Four bits per exponent, sufficient for determinants through barrier eight.
    if rows>15:raise ValueError('degree does not fit the monomial indexing')
    unit=[1<<(4*i) for i in range(nx)]
    p=[];q=[]
    for i in range(width):
        pp={unit[i]:1};qq={unit[i]:1}
        for j,v in enumerate(rays):
            x=v[i];k=unit[width+j]
            if x>0:pp[k]=x
            if x<0:qq[k]=-x
        p.append(pp);q.append(qq)
    weights={i+1:v for i,v in enumerate(p)}|{-i-1:v for i,v in enumerate(q)}
    total=signed_sum((1,v) for v in weights.values())
    mat=[]
    for x in range(1-n,n):
        rhs=signed_sum(((x+k>=n)-(x+k<=-n),v) for k,v in weights.items())
        row=[]
        for y in range(1-n,n):
            if y==0:val=rhs
            elif x==y:val=total
            else:val={k:-v for k,v in weights.get(y-x,{}).items()}
            row.append(tuple(val.items()))
        mat.append(row)
    dp={0:{0:1}}
    for i,row in enumerate(mat):
        nxt={}
        for cols in combinations(range(rows),i+1):
            mask=sum(1<<k for k in cols)
            poly=defaultdict(int)
            for j,col in enumerate(cols):
                sign=(-1)**(i+j)
                old=dp[mask^(1<<col)]
                for m,v in row[col]:
                    vv=sign*v
                    for s,b in old.items():poly[m+s]+=vv*b
            nxt[mask]={m:v for m,v in poly.items() if v}
        dp=nxt
    return dp[(1<<rows)-1]
