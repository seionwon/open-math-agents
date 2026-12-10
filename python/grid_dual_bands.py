"""Exact high-y bands for the open square grid using a wired exterior face."""
from functools import lru_cache
from math import comb
from pathlib import Path
import argparse
import csv
from flint import fmpz_poly as Poly
from grid_rank_bands import Band, placements, exact_path


def load_strip(A,path):
    with path.open() as stream:
        m,n,k,bits,stride=map(int,stream.readline().split())
        if k<A.k or stride<3*k+1:raise ValueError("incomplete dual band")
        v=int(stream.readline().strip(),16)
    unit=bits//8
    raw=v.to_bytes((k+1)*stride*unit,'little')
    rank=m*n
    result=[Poly() for _ in range(A.k+1)]
    translate=Poly([-1,1])
    for d in range(min(rank,A.k)+1):
        coeff=[int.from_bytes(raw[(d*stride+j)*unit:(d*stride+j+1)*unit],'little')
               for j in range(min(3*d,rank+m+n)+1)]
        a=Poly(coeff)(translate)
        for e in range(min(rank-d,A.k-d)+1):result[d+e]+=(-1)**e*comb(rank-d,e)*a
    assert result[0]==1
    return result


def load_square(A,n,path):
    rank=(n-1)**2
    row=[Poly() for _ in range(A.k+1)]
    with path.open() as stream:
        for r in csv.DictReader(stream):
            d=rank-int(r['y_degree'])
            if d<=A.k:row[d][int(r['x_degree'])]=int(r['coefficient'])
    assert row[0]==1
    return row


def exponents(n,k):
    out={}
    for a in range(1,n+4):
        for b in range(max(a,n+2),n+4):
            if a+b>k+5:continue
            d=sum((-1)**(3-i)*comb(3,i)*placements(n+i,a,b) for i in range(4))
            if a!=b:d*=2
            for i,s in enumerate((1,-2,1)):
                for j,t in enumerate((1,-2,1)):
                    u,v=sorted((a-i,b-j))
                    if u>=1:out[u,v]=out.get((u,v),0)+d*s*t
    return {p:d for p,d in out.items() if d}


def calculate(start,last,k,source,output,strips,precision):
    A=Band(k)
    @lru_cache(None)
    def strip(i,j):return load_strip(A,strips/f'{i}-{j}-{precision}.hex')
    prev=[load_square(A,n,exact_path(source,n)) for n in range(start,start+3)]
    output.mkdir(parents=True,exist_ok=True)
    for n in range(start,last-2):
        a,b,c=prev
        ans=A.mul(a,A.power(A.mul(c,A.inv(b)),3))
        for (i,j),e in sorted(exponents(n-1,k).items()):
            ans=A.mul(ans,A.power(strip(i,j),e))
        try:ref=exact_path(source,n+3)
        except FileNotFoundError:ref=None
        if ref:assert ans==load_square(A,n+3,ref),(n+3,k)
        count=0
        with (output/f'grid-{n+3}-dual-top-{k}.csv').open('w',newline='') as out:
            wr=csv.writer(out,lineterminator='\n');wr.writerow(('x_degree','y_degree','coefficient'))
            for d,row in enumerate(ans):
                for i,value in enumerate(row.coeffs()):
                    if value<0:raise ArithmeticError((n+3,d,i,value))
                    if value:wr.writerow((i,(n+2)**2-d,value));count+=1
        print('square',n+3,'dual rank deficits 0 to',k,'positive coefficients',count,
              'independent exact check',bool(ref),flush=True)
        prev=[b,c,ans]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ['start','last','order']:p.add_argument(n,type=int)
    for n in ['source','output','strips']:p.add_argument(n,type=Path)
    p.add_argument('precision',type=int)
    a=p.parse_args()
    calculate(a.start,a.last,a.order,a.source,a.output,a.strips,a.precision)
