"""Exact integer-coefficient determinant for the four-jump obstruction."""
from collections import Counter
from itertools import permutations
from math import prod
from pathlib import Path
NAMES=('r','s','t','u','a','c')
class Poly(dict):
    def __add__(self,y):
        result=Counter(self);result.update(y)
        return Poly((k,v) for k,v in result.items() if v)
    def __sub__(self,y): return self+(-y)
    def __neg__(self): return Poly((k,-v) for k,v in self.items())
    def __mul__(self,y):
        if isinstance(y,int): return Poly((k,v*y) for k,v in self.items() if y)
        s=Counter()
        for i,u in self.items():
            for j,v in y.items():s[tuple(x+y for x,y in zip(i,j))]+=u*v
        return Poly((k,v) for k,v in s.items() if v)
    __rmul__=__mul__
def variable(i): return Poly({tuple(int(i==j) for j in range(6)):1})
zero=Poly();one=Poly({(0,)*6:1})
r,s,t,u,a,c=map(variable,range(6))
def determinant(rows):
    n=len(rows);p=zero
    for perm in permutations(range(n)):
        sign=(-1)**sum(u>v for i,u in enumerate(perm) for v in perm[i+1:])
        p=p+sign*prod((rows[i][j] for i,j in enumerate(perm)),start=one)
    return p
def system():
    weights={1:r+a,2:s,3:t+5*a+2*c,4:u,-1:r,-2:s+4*a+c,-3:t,-4:u+2*a+c}
    z=sum(weights.values(),zero)
    pos=range(-2,3);m=[];rhs=[]
    for x in pos:
        m.append([(z if x==y else zero)-weights.get(y-x,zero) for y in pos])
        rhs.append(sum((v*((x+k>=3)-(x+k<=-3)) for k,v in weights.items()),zero))
    co=[]
    for i in range(5):
        minor=[[m[k][j] for j in range(5) if j!=2] for k in range(5) if k!=i]
        co.append((-1)**(i+2)*determinant(minor))
    dt=sum((h*v for h,v in zip(co,rhs)),zero)
    assert all(sum((co[i]*m[i][j] for i in range(5)),zero)==zero for j in (0,1,3,4))
    return m,rhs,co,dt
def show(p):
    parts=[]
    for m,v in sorted(p.items(),reverse=True):
        fac=[f'{x}^{n}' if n>1 else x for x,n in zip(NAMES,m) if n]
        fac=([str(abs(v))] if abs(v)!=1 or not fac else [])+fac
        parts.append(('- ' if v<0 else ('+ ' if parts else ''))+'*'.join(fac))
    return ' '.join(parts) or '0'
if __name__=='__main__':
    m,rhs,co,dt=system()
    print('cofactor terms',[len(p) for p in co],'central determinant terms',len(dt),
          'min, max',min(dt.values()),max(dt.values()))
    print('pure excess terms',[(k,v) for k,v in dt.items() if not any(k[:4])])
    print('nonpositive',[(k,v) for k,v in dt.items() if v<=0][:8])
