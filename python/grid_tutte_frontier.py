"""Support and exact Pareto frontier of the ordinary Tutte polynomial of an open square."""
import argparse
import csv
from math import comb,isqrt
from pathlib import Path


def semiperimeter(v):
    return 1+isqrt(4*v-1)


def four_partitions(limit):
    counts=[1]+[0]*limit
    for j in range(1,limit+1):
        for corner in range(4):
            for d in range(j,limit+1):counts[d]+=counts[d-j]
    return counts


def blocks(n,v):
    c=semiperimeter(v)
    for a in range(1,n+1):
        b=c-a
        if 1<=b<=n and a*b>=v:yield a,b


def connected_count(n,v,partitions):
    count=0
    for a,b in blocks(n,v):
        missing=a*b-v
        assert 0<=missing<min(a,b)
        count+=(n-a+1)*(n-b+1)*partitions[missing]
    return count


def rectangle_and_edge(n,a,b):
    placements=(n-a+1)*(n-b+1)
    all_edges=2*n*(n-1)
    # Outside edges equal total edges minus degree sum on the rectangle
    # plus its induced edge count. Sum the boundary degree defects.
    return (placements*(all_edges-2*a*b-a-b)
            +2*b*(n-b+1)+2*a*(n-a+1))


def top_boundary(n):
    if n<2:raise ValueError('the edge matroid must be connected with at least two elements')
    rank=n*n-1
    edges=2*n*(n-1)
    p=four_partitions(n)
    previous=0
    last=0
    for k in range(rank+1):
        v=k+1
        j=v+1-semiperimeter(v)
        if k==0:count=1
        elif k==1:count=edges-rank
        elif k==2:count=comb(edges-rank+1,2)
        else:
            count=connected_count(n,v,p)
            if j==previous:
                for a,b in blocks(n,k):
                    if a*b==k:count+=rectangle_and_edge(n,a,b)
                if k==6:
                    count+=comb((n-1)**2,2)-2*(n-1)*(n-2)-2*(n-2)**2
                count-=(rank-k+1)*last
        assert count>0
        yield rank-k,j,count
        previous,last=j,count


def frontier(n):
    previous=-1
    for i,j,z in top_boundary(n):
        if j>previous:yield i,j,z
        previous=j


def read(path,key):
    with path.open() as f:
        return {(int(z['x_degree']),int(z['y_degree'])):int(z[key]) for z in csv.DictReader(f)}


def check(n,path=None,mod=False,write=None):
    r=n*n-1
    c=[k+2-semiperimeter(k+1) for k in range(r+1)]
    support=sum(j+1 for j in c)-1
    f=list(frontier(n))
    top=list(top_boundary(n))
    assert len(f)==(n-1)**2+1
    if path:
        data=read(path,'coefficient_mod_2_32' if mod else 'coefficient')
        for i,j,z in top:assert (z%(1<<32) if mod else z)==data.get((i,j),0),(n,i,j,z)
        assert all(0<=i<=r and 0<=j<=c[r-i] and (i or j) for i,j in data)
        if not mod:assert len(data)==support
    if write:
        with write.open('w',newline='') as stream:
            writer=csv.writer(stream,lineterminator='\n')
            writer.writerow(('x_degree','y_degree','coefficient'));writer.writerows(top)
    print('square',n,'positive coefficients',support,'exact Pareto corners',len(f),
          'complete boundary cells',len(top),'largest boundary coefficient',max(z for i,j,z in top),'checked',path or 'formula')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('n',type=int)
    p.add_argument('--compare',type=Path);p.add_argument('--mod32',action='store_true')
    p.add_argument('--output',type=Path)
    a=p.parse_args();check(a.n,a.compare,a.mod32,a.output)
