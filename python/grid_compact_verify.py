"""Check an entire 16 by 16 open-grid Tutte table at a specified binary precision."""
import argparse
from csv import reader, DictReader
from math import comb
from pathlib import Path
from grid_triangular_decode import max_cycles


def triples(path):
    with path.open() as f:
        data = reader(f)
        next(data)
        return [tuple(map(int,row)) for row in data]


def records(path):
    with path.open() as f:
        return list(DictReader(f))


def shift_one(poly, mask):
    # Horner multiplication by (z+1), from ordinary to rank/nullity.
    shifted = []
    for c in reversed(poly):
        shifted = ([(c + (shifted[0] if shifted else 0)) & mask] +
                   [(a+b) & mask for a,b in zip(shifted,shifted[1:])] + shifted[-1:])
    return shifted


def verify(bits, table, notes):
    n, rank, null, edges = 16, 255, 225, 480
    mask = (1<<bits)-1
    values = triples(table)
    grid = [[0]*(null+1) for _ in range(rank+1)]
    for i,j,z in values:
        assert 0<=i<=rank and 0<=j<=max_cycles(rank-i) and (i,j)!=(0,0)
        assert grid[i][j]==0 and 1<=z<=mask
        grid[i][j]=z
    def ev(poly,x):
        v=0
        for a in reversed(poly):v=(v*x+a)&mask
        return v
    def point(x,y):return ev([ev(row,y) for row in grid],x)
    odd={(i,j) for i,j,z in triples(notes/'grid-16-tutte-mod2.csv') if z==1}
    assert {(i,j) for i,j,z in values if z&1}==odd and len(odd)==8704
    support=sum(max_cycles(rank-i)+1 for i in range(rank+1))-1
    assert support==27815
    signed=[row for row in records(notes/'grid-exact-values.csv') if int(row['side'])==n]
    assert len(signed)==25
    for row in signed:
        assert point(int(row['x']),int(row['y']))==int(row['tutte_value'])&mask
    newton=[row for row in records(notes/'grid-newton-32.csv') if int(row['side'])==n]
    assert len(newton)==80
    memo={}
    def sample(i,j):
        if (i,j) not in memo:memo[i,j]=point(4*i-1,4*j-1)
        return memo[i,j]
    for row in newton:
        i,j=int(row['u_order']),int(row['v_order'])
        diff=sum((-1)**(i+j-u-v)*comb(i,u)*comb(j,v)*sample(u,v)
                 for u in range(i+1) for v in range(j+1))
        assert (diff&mask)==int(row['coefficient_mod_2_32'])&mask
    axes=0
    for axis,tab,name in [('x',grid,'forests'),('y',list(zip(*grid)),'connected')]:
        for fixed,file in [(0,f'grid-16-{axis}-fixed-0.csv'),(1,f'grid-16-{name}.csv')]:
            data=records(notes/file)
            assert [int(row['degree']) for row in data]==list(range(len(tab)))
            assert [ev(poly,fixed) for poly in tab]==[int(row['tutte_coefficient'])&mask for row in data]
            axes+=len(data)
    assert axes==964
    exact={}
    for name in ['top-48','dual-top-18','top-boundary']:
        for i,j,z in triples(notes/f'grid-16-{name}.csv'):
            assert grid[i][j]==z&mask
            assert (i,j) not in exact or exact[i,j]==z
            exact[i,j]=z
    for i,row in enumerate(grid):
        for j,z in enumerate(row):
            if i>=rank-48 or j>=null-18:assert z==exact.get((i,j),0)&mask
    ys=[shift_one(row,mask) for row in grid]
    shifted=list(zip(*(shift_one(col,mask) for col in zip(*ys))))
    partial=triples(notes/'grid-16-low-components-mod32.csv')
    assert len(partial)==12551
    assert all(shifted[i][j]==(z&mask) for i,j,z in partial)
    totals=[0]*(edges+1)
    for i,row in enumerate(shifted):
        for j,z in enumerate(row):
            if z:
                assert rank-i+j<=edges and j<=max_cycles(rank-i)
                totals[rank-i+j]+=z
    assert all((s&mask)==(comb(edges,m)&mask) for m,s in enumerate(totals))
    print('modulus',mask+1,'positive integer support',support,'nonzero residues',len(values),
          'odd coefficients',len(odd),'matching upper-band and boundary coefficients',len(exact))
    print('checked',len(signed),'exact signed points,',len(newton),'multivariate differences,',
          axes,'axis and specialization coefficients,',len(partial),'partial independent rank/nullity residues,',
          len(totals),'edge layers; T(1,1) modulo the modulus =',point(1,1))
    return grid


def wolfram(bits,grid,path):
    import re
    key='OpenGridTutte16Mod'+str(1<<bits)
    data=[row[:max((j+1 for j,x in enumerate(row) if x),default=0)] for row in grid]
    body='{' + ',\n'.join('{'+','.join(map(str,row))+'}' for row in data) + '}'
    lines=[f'BeginPackage["{key}`"]',
           f'{key}::usage = "{key}[x,y] gives the 16 by 16 grid Tutte polynomial with coefficients reduced modulo {1<<bits}.";','Begin["`Private`"]',
           'coefficients = '+body+';',f'{key}[x_Integer,y_Integer] := Fold[Mod[#1*x+#2,{1<<bits}]&,0,Reverse[Fold[Mod[#1*y+#2,{1<<bits}]&,0,Reverse[#]]& /@ coefficients]];',
           f'{key}[x_,y_] := FromDigits[Reverse[FromDigits[Reverse[#],y]& /@ coefficients],x];','End[]','EndPackage[]']
    path.write_text('\n'.join(lines)+'\n')
    payload=path.read_text().split('coefficients = {',1)[1].split('};',1)[0]
    assert [[int(x) for x in row.split(',') if x] for row in re.findall(r'\{([0-9,]*)\}',payload)]==data


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bits',type=int,choices=(8,16,32)); parser.add_argument('table',type=Path)
    parser.add_argument('notes',type=Path);parser.add_argument('--wolfram',type=Path)
    args=parser.parse_args()
    result=verify(args.bits,args.table,args.notes)
    if args.wolfram:wolfram(args.bits,result,args.wolfram)
