"""Cover the normalized five-step difference cone by rational triangles."""
from fractions import Fraction as F
from walk_cone_det import normalize,det_coeffs
from math import gcd
from pathlib import Path
import json

def clip(poly,f,sign):
    out=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        A=sign*f(a);B=sign*f(b)
        if A>=0:out.append(a)
        if A*B<0:
            out.append(tuple((A*v-B*u)/(A-B) for u,v in zip(a,b)))
    return out

def det2(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

def regions():
    for sign in (-1,1):
        tri=[(F(0),F(0)),(F(1,4),F(0)),(F(0),F(1))]
        def dif(v):
            a,z=v;b=1-z;d=sign*z
            return (a,-b,2*b-3*a+d,2*a-b-2*d,d)
        def low(v):return 2*sign*v[1]+3*(1-v[1])
        def high(v):return sign*v[1]-(1-v[1])+2*v[0]
        cells=[tri]
        for f in (lambda v:dif(v)[2],lambda v:dif(v)[3],low,high):
            nxt=[]
            for cell in cells:
                for s in (-1,1):
                    poly=clip(cell,f,s)
                    if len(poly)>=3 and any(det2(poly[0],poly[i],poly[i+1]) for i in range(1,len(poly)-1)):
                        nxt.append(poly)
            cells=nxt
        for cell in cells:
            center=tuple(sum(x[i] for x in cell)/len(cell) for i in (0,1))
            n,sgn=(4,1) if low(center)<0 else ((4,-1) if high(center)>0 else (3,1))
            for i in range(1,len(cell)-1):
                pts=[cell[0],cell[i],cell[i+1]]
                if not det2(*pts):continue
                yield [normalize(dif(x)) for x in pts],n,sgn

def run():
    records=[]
    for ix,(rays,n,sgn) in enumerate(regions()):
        poly=det_coeffs(rays,n)
        co=[v*sgn for v in poly.values()]
        pure=[poly.get((2*n-1)<<(4*(5+i)),0)*sgn for i in range(3)]
        neg=sum(x<0 for x in co)
        records.append(dict(id=ix,rays=rays,barrier=n,sign=sgn,terms=len(co),negative=neg,least=min(co),pure=pure))
        print(ix,n,sgn,'negative/total',neg,len(co),'pure',pure,'rays',rays,flush=True)
    Path('walk5-cells.json').write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':run()
