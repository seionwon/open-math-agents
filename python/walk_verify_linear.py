"""Check a rational subdivision and its integer random-walk determinant certificates.

Usage: python3 walk_verify_linear.py walk-linear-6.json
Requires only walk_cone_det.py and the Python standard library.
"""
from collections import Counter,defaultdict
from functools import reduce
import json
from math import gcd,prod
from pathlib import Path
from random import Random
import sys
from walk_cone_det import det_coeffs

def second_difference(x):
    out=[0]*(len(x)+2)
    for i,v in enumerate(x):out[i]+=v;out[i+1]-=2*v;out[i+2]+=v
    return tuple(out)

def sector(m,mask):
    rows=[]
    for i in range(m-2):
        x=[0]*(m-2)
        if i==0:x[0],x[1]=1,-2
        elif i==1:x[1]=-1
        else:x[i]=1 if mask&(1<<(i-2)) else -1
        rows.append(second_difference(x))
    return tuple(rows)

def bareiss(a):
    a=[r[:] for r in a];d=1;sgn=1
    for k in range(len(a)-1):
        pivot=next((j for j in range(k,len(a)) if a[j][k]),None)
        if pivot is None:return 0
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];sgn=-sgn
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j],r=divmod(a[k][k]*a[i][j]-a[i][k]*a[k][j],d)
                assert r==0
        d=a[k][k]
    return sgn*a[-1][-1]

def direct(rays,x,n):
    m=len(rays[0]);w={k+1:x[k] for k in range(m)}
    w.update({-k-1:x[k] for k in range(m)})
    for c,r in zip(x[m:],rays):
        for k,v in enumerate(r,1):
            if v>=0:w[k]+=c*v
            else:w[-k]-=c*v
    sites=range(1-n,n);total=sum(w.values());mat=[]
    for i in sites:
        rhs=sum(v*((i+k>=n)-(i+k<=-n)) for k,v in w.items())
        mat.append([rhs if j==0 else total if i==j else -w.get(j-i,0) for j in sites])
    return bareiss(mat)

def check_leaf(rays,coeff,rng):
    m=len(rays[0]);nv=m+len(rays);top=len(coeff)+1;deg=2*top-1
    assert 2<=top<=8 and any(coeff)
    assert all(not min(r[i] for r in rays)<0<max(r[i] for r in rays) for i in range(m))
    assert all(sum(r)==sum(i*v for i,v in enumerate(r,1))==0 and r[0]>=0 and -r[1]>=4*r[0] for r in rays)
    weight=[2]*m+[sum(map(abs,r)) for r in rays];monomials=[1<<(4*i) for i in range(nv)]
    # Horner from the smallest barrier to the largest, in the square of total mass.
    F={}
    for n,scale in enumerate(coeff,2):
        if F:
            for _ in range(2):
                grown=defaultdict(int)
                for u,v in F.items():
                    for h,c in zip(monomials,weight):grown[u+h]+=c*v
                F={k:v for k,v in grown.items() if v}
        if scale:
            for u,v in det_coeffs(rays,n).items():F[u]=F.get(u,0)+scale*v
    F={k:v for k,v in F.items() if v}
    assert F and min(F.values())>0
    assert all(F.get(deg<<(4*i),0)>0 for i in range(m,nv))
    for _ in range(3):
        x=[rng.randrange(-3,7) for _ in range(nv)]
        total=sum(a*b for a,b in zip(x,weight))
        expect=sum(scale*direct(rays,x,n)*total**(2*(top-n)) for n,scale in enumerate(coeff,2))
        powers=[[v**i for i in range(deg+1)] for v in x]
        value=sum(v*prod(p[(k>>(4*i))&15] for i,p in enumerate(powers)) for k,v in F.items())
        assert value==expect
    return top,len(F)

def verify(source):
    raw=json.loads(Path(source).read_text());m=raw['width'];cells=raw['cells']
    assert 4<=m<=12
    stack=[(str(i),sector(m,i)) for i in range(1<<(m-4))]
    seen=set();counts=Counter();terms=0;rng=Random(195198+m)
    while stack:
        key,rays=stack.pop()
        assert key not in seen;seen.add(key);d=cells[key]
        if 'combination' in d:
            n,v=check_leaf(rays,d['combination'],rng);counts[n]+=1;terms+=v
        else:
            i,j,a,b=d['split']
            assert 0<=i<len(rays) and 0<=j<len(rays) and i!=j and a>0 and b>0
            ray=[a*v+b*w for v,w in zip(rays[i],rays[j])]
            g=reduce(gcd,ray);assert g>0
            primitive=tuple(x//g for x in ray)
            for t,h in enumerate((i,j)):
                stack.append((key+'.'+str(t),tuple(primitive if k==h else r for k,r in enumerate(rays))))
    assert seen==cells.keys()
    print(m,'jump sizes on each side;',len(seen),'nodes;',sum(counts.values()),'leaves',dict(sorted(counts.items())),
          ';',terms,'strictly positive coefficients;',3*sum(counts.values()),'independent Bareiss evaluations.')
if __name__=='__main__':
    verify(sys.argv[1])
