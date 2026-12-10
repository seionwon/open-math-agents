"""Audit exact grid bands against independent evaluations, axes and residues."""
import argparse
import csv
from math import comb
from pathlib import Path
from grid_integer_lifts import coefficients
from grid_modular_verify import rows


def matrix(path,key='coefficient'):
    d={}
    for r in rows(path):
        ij=int(r['x_degree']),int(r['y_degree'])
        z=int(r[key])
        assert ij not in d and z>0
        d[ij]=z
    return d


def check(n,root,primal,dual,k,l,intervals=None):
    rank=n*n-1
    nullity=(n-1)**2
    p,q=matrix(primal),matrix(dual)
    assert all(rank-k<=i<=rank and 0<=j<=nullity for i,j in p)
    assert all(0<=i<=rank and nullity-l<=j<=nullity for i,j in q)
    row,axis_x=coefficients(n,root,'x')
    col,axis_y=coefficients(n,root,'y')
    z={}
    for i in range(rank-k,rank+1):
        assert sum(p.get((i,j),0) for j in range(nullity+1))==row[i]
        assert p.get((i,0),0)==axis_x[i]
        for j in range(nullity+1):z[i,j]=p.get((i,j),0)
    for j in range(nullity-l,nullity+1):
        assert sum(q.get((i,j),0) for i in range(rank+1))==col[j]
        assert q.get((0,j),0)==axis_y[j]
        for i in range(rank+1):
            if (i,j) in z:assert z[i,j]==q.get((i,j),0)
            z[i,j]=q.get((i,j),0)
    modular=root/f'grid-{n}-mod32.csv'
    if modular.exists():
        m=matrix(modular,'coefficient_mod_2_32')
        assert all((val&0xffffffff)==m.get(ij,0) for ij,val in z.items())
    # Many edge-cardinality checks use only a single band: their test
    # polynomial is z^rank T(1+1/z,1+z)=(1+z)^edges.
    E=2*n*(n-1)
    for r in list(range(k+1))+list(range(E-l,E+1)):
        total=0
        for (i,j),val in z.items():
            d=r-rank+i
            if 0<=d<=i+j:total+=val*comb(i+j,d)
        assert total==comb(E,r),(n,r)
    print('side',n,'high-x positive',len(p),'high-y positive',len(q),
          'known positive union',sum(bool(v) for v in z.values()),'degrees covered',len(z),
          'maximum digits',max(len(str(v)) for v in z.values()),
          'edge layers',k+l+2,'residues checked',bool(modular.exists()))
    if intervals:
        src,dst=intervals
        fixed=0
        with dst.open('w',newline='') as f:
            header=('x_degree','y_degree','least_possible_integer','greatest_possible_integer')
            wr=csv.writer(f,lineterminator='\n');wr.writerow(header)
            for entry in rows(src):
                i,j,lo,hi=(int(entry[x]) for x in header)
                if (i,j) in z:
                    val=z[i,j]
                    assert lo<=val<=hi and (val-lo)%2**32==0
                    lo=hi=val
                if lo==hi:fixed+=1
                wr.writerow((i,j,lo,hi))
        print('fixed allowed entries before propagating new constraints',fixed)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('side',type=int)
    for x in ['folder','primal','dual']:p.add_argument(x,type=Path)
    p.add_argument('k',type=int);p.add_argument('l',type=int)
    p.add_argument('--intervals',nargs=2,type=Path)
    a=p.parse_args();check(a.side,a.folder,a.primal,a.dual,a.k,a.l,a.intervals)
