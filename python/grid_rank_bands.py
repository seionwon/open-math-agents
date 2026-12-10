"""Exact high-x Tutte bands by finite-lattice interpolation on open squares."""
import argparse
import csv
from functools import lru_cache
from math import comb
from pathlib import Path
from flint import fmpz_poly as Poly


class Band:
    """Power series in rank deficit z with integer polynomials in y."""
    def __init__(self,order):
        self.k=order
        self.one=[Poly([1])]+[Poly() for _ in range(order)]
    def mul(self,a,b):
        k=self.k
        return [sum((a[i]*b[d-i] for i in range(d+1) if a[i] and b[d-i]),Poly()) for d in range(k+1)]
    def inv(self,a):
        if a[0]!=1:raise ValueError('rank-deficit series has nonunit constant')
        b=[Poly([1])]
        for d in range(1,self.k+1):
            b.append(-sum((a[i]*b[d-i] for i in range(1,d+1) if a[i] and b[d-i]),Poly()))
        return b
    def power(self,a,e):
        if e<0:return self.power(self.inv(a),-e)
        v=self.one
        while e:
            if e&1:v=self.mul(v,a)
            e//=2
            if e:a=self.mul(a,a)
        return v
    def load_square(self,n,path):
        a=[Poly() for _ in range(self.k+1)]
        with path.open() as f:
            for row in csv.DictReader(f):
                k=n*n-1-int(row['x_degree'])
                if k<=self.k:a[k][int(row['y_degree'])]=int(row['coefficient'])
        assert a[0]==1
        return a
    def load_strip(self,path):
        with path.open() as stream:
            w,l,precision,bits,stride=map(int,stream.readline().split())
            if precision<self.k:raise ValueError('strip below desired order')
            num=int(stream.readline().strip(),16)
        byte_size=bits//8
        raw=num.to_bytes((precision+1)*stride*byte_size,'little')
        rank=w*l-1
        result=[Poly() for _ in range(self.k+1)]
        translate=Poly([-1,1])
        for d in range(min(rank,self.k)+1):
            coefs=[int.from_bytes(raw[(d*stride+j)*byte_size:(d*stride+j+1)*byte_size],'little')
                   for j in range(min((w-1)*(l-1),self.k)+1)]
            a=Poly(coefs)(translate)
            for e in range(min(rank-d,self.k-d)+1):result[d+e]+=(-1)**e*comb(rank-d,e)*a
        assert result[0]==1
        return result


def placements(n,a,b):return max(0,n-a+1)*max(0,n-b+1)

def rectangle_exponents(n,order):
    # The multiplicative third difference uses only rectangles crossing
    # a side threshold. Their outer facial cycle forces order >=2a+2b-5.
    out={}
    for a in range(2,n+4):
        for b in range(a,n+4):
            if 2*(a+b)-5>order or b<=n+1:continue
            d=sum((-1)**(3-i)*comb(3,i)*placements(n+i,a,b) for i in range(4))
            if a!=b:d*=2
            for i,s in enumerate((1,-2,1)):
                for j,t in enumerate((1,-2,1)):
                    u,v=sorted((a-i,b-j))
                    if u>=1:out[u,v]=out.get((u,v),0)+d*s*t
    return {x:v for x,v in out.items() if v}

def next_square(n,algebra,prev,strip):
    a,b,c=prev
    base=algebra.mul(a,algebra.power(algebra.mul(c,algebra.inv(b)),3))
    # Apply W_ab=second difference in each dimension multiplicatively.
    for (i,j),exponent in sorted(rectangle_exponents(n,algebra.k).items()):
        val=strip(i,j)
        base=algebra.mul(base,algebra.power(val,exponent))
    return base

def write_band(n,a,path):
    count=0
    with path.open('w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(('x_degree','y_degree','coefficient'))
        for d,row in enumerate(a):
            for j,z in enumerate(row.coeffs()):
                if z<0:raise ArithmeticError(('negative coefficient',n,d,j,z))
                if z:w.writerow((n*n-1-d,j,z));count+=1
    return count

def exact_path(folder,n):
    for stem in [f'grid-tutte-{n}.csv',f'tutte-{n}.csv']:
        if (folder/stem).exists():return folder/stem
        if (folder.parent/stem).exists():return folder.parent/stem
    raise FileNotFoundError(n)

def calculate(n0,last,k,folder,output,strips=None,precision=None):
    folder=folder.resolve()
    A=Band(k)
    @lru_cache(None)
    def strip(i,j):
        if not strips:raise ValueError(f'strip {i} by {j} required at order {k}')
        return A.load_strip(strips/f'{i}-{j}-{precision or k}.hex')
    prev=[A.load_square(n,exact_path(folder,n)) for n in range(n0,n0+3)]
    output.mkdir(exist_ok=True,parents=True)
    for n in range(n0,last-2):
        d=next_square(n,A,prev,strip)
        try:reference=exact_path(folder,n+3)
        except FileNotFoundError:reference=None
        if reference:
            assert d==A.load_square(n+3,reference),(n,k)
        count=write_band(n+3,d,output/f'grid-{n+3}-top-{k}.csv')
        print('square',n+3,'rank deficits 0 to',k,'positive coefficients',count,
              'independent exact comparison',bool(reference),flush=True)
        prev=[prev[1],prev[2],d]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('start',type=int);p.add_argument('last',type=int);p.add_argument('order',type=int)
    p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--strips',type=Path);p.add_argument('--precision',type=int)
    a=p.parse_args()
    calculate(a.start,a.last,a.order,a.source,a.output,a.strips,a.precision)
