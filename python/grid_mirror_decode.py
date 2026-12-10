"""Verify and convert the full square-grid rank polynomial in characteristic two."""
import argparse,csv
from math import comb
from grid_tutte_frontier import top_boundary
from pathlib import Path
from grid_modular_decode import modulus,specs
from grid_triangular_decode import max_cycles,read_sample


def records(path):
    with path.open() as f:return list(csv.DictReader(f))


def subsets(mask):
    i=mask
    while True:
        yield i
        if i==0:break
        i=(i-1)&mask


def shift(rows):
    """Translate u=x+1 and v=y+1 over F_2 using Lucas' theorem."""
    transform=[0]*len(rows)
    for i,row in enumerate(rows):
        new=0
        while row:
            bit=row & -row;row^=bit
            for k in subsets(bit.bit_length()-1):new^=1<<k
        for k in subsets(i):transform[k]^=new
    return transform


def gf_rem(x,f):
    while x.bit_length()>=f.bit_length():
        x^=f<<(x.bit_length()-f.bit_length())
    return x


def verify(n,root,output):
    rank=n*n-1;dy=(n-1)**2
    rows=[0]*(rank+1)
    for r in records(root/f'grid-{n}-mirror-rank-mod2.csv'):
        i,j,z=map(int,r.values())
        assert z==1 and not (rows[i]>>j)&1
        rows[i]|=1<<j
    ordinary=shift(rows)
    assert shift(ordinary)==rows
    assert all(q.bit_length()<=max_cycles(rank-i)+1 for i,q in enumerate(rows))
    assert all(q.bit_length()<=max_cycles(rank-i)+1 for i,q in enumerate(ordinary))
    exact=root/'grid14-published'/f'tutte-{n}.csv'
    if exact.exists():
        known=[0]*(rank+1)
        for entry in records(exact):
            i,j,z=map(int,entry.values())
            if z%2:known[i]|=1<<j
        assert known==ordinary,(n,'full integer reference')
    if n==15:
        ref=[0]*(rank+1)
        for entry in records(root/'grid-15-mod32.csv'):
            i,j,z=map(int,entry.values())
            if z%2:ref[i]|=1<<j
        assert ref==ordinary
    for i,j,z in top_boundary(n):assert ((ordinary[i]>>j)&1)==z%2
    edges=2*n*(n-1);by_size=[0]*(edges+1)
    for i,q in enumerate(rows):
        while q:
            bit=q&-q;q^=bit
            by_size[rank-i+bit.bit_length()-1]^=1
    assert by_size==[comb(edges,t)%2 for t in range(edges+1)]
    if n>=15:
        for tail in ['top-48','dual-top-18']:
            band=root/'grid-rank-bands'/f'grid-{n}-{tail}.csv'
            for v in records(band):
                i,j,z=map(int,v.values());assert ((ordinary[i]>>j)&1)==z%2
    if n==16:
        x0=records(root/'grid-16-x-fixed-0.csv');y0=records(root/'grid-16-y-fixed-0.csv')
        forest=records(root/'grid-16-forests.csv');connected=records(root/'grid-16-connected.csv')
        for i in range(rank+1):
            assert (rows[i]&1)==int(forest[i]['subgraph_count'])%2
            assert (ordinary[i]&1)==int(x0[i]['tutte_coefficient'])%2
            assert ordinary[i].bit_count()%2==int(forest[i]['tutte_coefficient'])%2
        for j in range(dy+1):
            assert ((rows[0]>>j)&1)==int(connected[j]['subgraph_count'])%2
            assert ((ordinary[0]>>j)&1)==int(y0[j]['tutte_coefficient'])%2
            assert sum((q>>j)&1 for q in ordinary)%2==int(connected[j]['tutte_coefficient'])%2
        for fn in ['grid-16-top-boundary.csv','grid-rank-bands/grid-16-top-48.csv',
                   'grid-rank-bands/grid-16-dual-top-18.csv']:
            for i,j,z in (map(int,v.values()) for v in records(root/fn)):
                assert ((ordinary[i]>>j)&1)==z%2
        nx,ny,xs,ys=specs(n);count=0
        for a in xs:
            for b in ys:
                folder=root/'grid-mod32-16'
                if not (folder/f'r-{a}-{b}.txt').exists():continue
                expected=read_sample(folder,n,nx,ny,a,b)
                yr=[gf_rem(q,(1<<ny)|b) for q in rows]
                for j in range(ny):
                    col=sum(((q>>j)&1)<<i for i,q in enumerate(yr))
                    actual=gf_rem(col,(1<<nx)|a)
                    assert all(((actual>>i)&1)==(expected[j][i]&1) for i in range(nx))
                count+=1
        print('independent full-width bivariate quotient checks',count)
    with output.open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('x_degree','y_degree','tutte_coefficient_mod_2'))
        for i,row in enumerate(ordinary):
            out.writerows((i,j,1) for j in range(row.bit_length()) if (row>>j)&1)
    print('side',n,'odd rank-nullity counts',sum(q.bit_count() for q in rows),
          'odd ordinary coefficients',sum(q.bit_count() for q in ordinary),'exact historical check',exact.exists())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int);p.add_argument('folder',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();verify(a.n,a.folder,a.output)
