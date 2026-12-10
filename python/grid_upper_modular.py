"""Recover the complete high-y end of a grid Tutte polynomial from early x columns."""
import argparse
import csv
from math import comb
from pathlib import Path
import grid_modular_decode as full
import grid_triangular_decode as triangular


def recover_top(n,bits,limit,folder):
    mask=(1<<bits)-1
    full.MASK=triangular.MASK=mask
    nx,ny,xs,ys=full.specs(n); sizes=triangular.shape(n)
    assert 1<=limit<=len(xs)
    first_stage=sizes[limit] if limit<len(xs) else 0
    first_y=ny*first_stage
    dx,dy=n*n-1,(n-1)**2
    ycrt=full.Interpolation(ny,ys)
    by_stage=[[] for _ in ys]
    for x,count in zip(xs[:limit],sizes):
        obs=[triangular.read_sample(folder,n,nx,ny,x,y) for y in ys[:count]]
        for i in range(nx):
            values=[[sample[j][i] for j in range(ny)] for sample in obs]
            for level,part in enumerate(triangular.stages(ycrt,values)):
                if level<first_stage:continue
                if i==0:by_stage[level].append([])
                by_stage[level][-1].append(part)
    raw=[[0]*(dy+ny) for _ in range(dx+1)]
    for level in range(first_stage,len(ys)):
        blocks=by_stage[level]
        assert len(blocks)==sum(s>level for s in sizes)
        xcrt=full.Interpolation(nx,xs[:len(blocks)])
        product=ycrt.stages[level][0]
        polys=[xcrt.run([[obs[i][j] for i in range(nx)] for obs in blocks]) for j in range(ny)]
        for i,poly in enumerate(zip(*polys)):
            if i>dx or triangular.max_cycles(dx-i)<ny*level:
                assert not any(poly)
                continue
            for j,v in enumerate(full.mul(product,list(poly))):
                if j>=first_y:raw[i][j]=(raw[i][j]+v)&mask
    for i,row in enumerate(raw):
        assert not any(row[triangular.max_cycles(dx-i)+1:])
    rank=[row[:dy+1] for row in raw]
    partial_y=[full.shift_minus_one(row) for row in rank]
    ordinary=list(zip(*(full.shift_minus_one(col) for col in zip(*partial_y))))
    return first_y,rank,ordinary


def read3(path):
    with path.open() as f:
        reader=csv.reader(f);next(reader)
        return [tuple(map(int,row)) for row in reader]


def verify(n,bits,start,rank,ordinary,reference,reference_bits,notes):
    dx,dy,E=n*n-1,(n-1)**2,2*n*(n-1)
    mask=(1<<bits)-1
    cells=[(i,j) for i in range(dx+1) for j in range(start,triangular.max_cycles(dx-i)+1)]
    if reference is not None:
        smaller=(1<<min(bits,reference_bits))-1
        table={(i,j):z for i,j,z in read3(reference)}
        assert all((ordinary[i][j]&smaller)==(table.get((i,j),0)&smaller) for i in range(dx+1)
                   for j in range(start,dy+1))
    edge=[0]*(E+1)
    for i,j in cells:edge[dx-i+j]+=rank[i][j]
    for e in range(dx+start,E+1):assert edge[e]&mask==comb(E,e)&mask
    if notes:
        for specialization,at in [('y-fixed-0',0),('connected',1)]:
            with (notes/f'grid-{n}-{specialization}.csv').open() as stream:
                rec=list(csv.DictReader(stream))
            for j in range(start,dy+1):
                s=ordinary[0][j] if at==0 else sum(row[j] for row in ordinary)
                assert s&mask==int(rec[j]['tutte_coefficient'])&mask
        for i,j,z in read3(notes/f'grid-{n}-dual-top-18.csv'):
            if j>=start:assert ordinary[i][j]==z&mask
        t={(i,j):z for i,j,z in read3(notes/f'grid-{n}-low-components-mod32.csv')}
        for i,j in cells:
            if (i,j) in t:assert rank[i][j]==t[i,j]&mask
    print('side',n,'modulus',mask+1,'complete ordinary and shifted y degrees',start,'through',dy,
          'support cells',len(cells),'edge layers',max(0,E-dx-start+1),'through',E,flush=True)
    return cells


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int);p.add_argument('bits',type=int);p.add_argument('x_columns',type=int)
    p.add_argument('samples',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--reference',type=Path);p.add_argument('--reference-bits',type=int,default=32)
    p.add_argument('--notes',type=Path)
    a=p.parse_args()
    cutoff,r,o=recover_top(a.side,a.bits,a.x_columns,a.samples)
    cells=verify(a.side,a.bits,cutoff,r,o,a.reference,a.reference_bits,a.notes)
    with a.output.open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('first_degree','second_degree','ordinary_tutte_residue','rank_nullity_residue'))
        out.writerows((i,j,o[i][j],r[i][j]) for i,j in cells)
