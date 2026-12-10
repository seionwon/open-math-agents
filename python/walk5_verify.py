"""Verify every signed coefficient and the exact cover of the five-step direction space."""
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
from walk_cone_det import det_coeffs

def cross(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def area2(poly):
    if len(poly)<3:return 0
    return abs(sum(cross(poly[0],p,q) for p,q in zip(poly[1:-1],poly[2:])))
def intersection(a,b):
    for v,w in zip(b,b[1:]+b[:1]):
        poly=[]
        for p,q in zip(a,a[1:]+a[:1]):
            x=cross(v,w,p);y=cross(v,w,q)
            if x>=0:poly.append(p)
            if x*y<0:poly.append(tuple((x*j-y*i)/(x-y) for i,j in zip(p,q)))
        a=poly
    return a
def det_exact(mat):
    M=[row[:] for row in mat];n=len(mat);prev=1;sgn=1
    for k in range(n-1):
        h=next((h for h in range(k,n) if M[h][k]),None)
        if h is None:return 0
        if h!=k:M[k],M[h]=M[h],M[k];sgn=-sgn
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j],rem=divmod(M[k][k]*M[i][j]-M[i][k]*M[k][j],prev)
                if rem:raise ValueError('invalid fraction-free elimination')
        prev=M[k][k]
    return sgn*M[-1][-1]
def direct(rays,values,n):
    m=len(rays[0]);p=values[:m];q=p[:]
    for ray,k in zip(rays,values[m:]):
        for j,v in enumerate(ray):
            p[j]+=k*max(v,0);q[j]+=k*max(-v,0)
    W={j+1:v for j,v in enumerate(p)}|{-j-1:v for j,v in enumerate(q)}
    mass=sum(W.values())
    M=[]
    for x in range(1-n,n):
        M.append([sum(((x+j>=n)-(x+j<=-n))*v for j,v in W.items()) if y==0
                  else (mass if x==y else -W.get(y-x,0)) for y in range(1-n,n)])
    return det_exact(M)
def evaluate(poly,nums):
    powers=[[v**j for j in range(8)] for v in nums]
    from math import prod
    return sum(v*prod(P[(k>>(4*i))&15] for i,P in enumerate(powers)) for k,v in poly.items())
def verify(path):
    data=json.loads(path.read_text());cover={-1:[],1:[]};terms=checks=0
    rng=Random(195198)
    for row in data:
        rays=row['rays'];n,sgn=row['barrier'],row['sign']
        assert n in (3,4) and sgn in (-1,1) and len(rays)==3
        poly=det_coeffs(rays,n)
        assert len(poly)==row['terms'] and min(sgn*v for v in poly.values())>0
        pure=[sgn*poly.get((2*n-1)<<(4*(5+i)),0) for i in range(3)]
        assert min(pure)>0 and pure==row['pure']
        assert all(not (min(v[i] for v in rays)<0<max(v[i] for v in rays)) for i in range(5))
        for ray in rays:
            assert len(ray)==5 and sum(ray)==sum(j*v for j,v in enumerate(ray,1))==0
            assert ray[0]>=0 and -ray[1]>=4*ray[0]
        sign=1 if any(v[4]>0 for v in rays) else -1
        pts=[]
        for v in rays:
            den=-v[1]+abs(v[4]);pt=(F(v[0],den),F(abs(v[4]),den));pts.append(pt)
            assert pt[0]>=0 and pt[1]>=0 and 4*pt[0]+pt[1]<=1
        ori=cross(*pts)
        assert ori
        if ori<0:pts.reverse()
        cover[sign].append(pts)
        for _ in range(8):
            x=[rng.randrange(-3,8) for _ in range(8)]
            assert direct(rays,x,n)==evaluate(poly,x);checks+=1
        terms+=len(poly)
    for tris in cover.values():
        assert sum(area2(p) for p in tris)==F(1,4)
        for a,b in combinations(tris,2):assert area2(intersection(a,b))==0
    print(len(data),'cones;',terms,'nonzero signed determinant coefficients;',checks,
          'independent Bareiss specializations; both normalized triangles covered exactly')
if __name__=='__main__':
    import sys
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path('walk5-cells.json'))
