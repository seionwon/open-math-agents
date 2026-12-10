"""Check low component-count rows against full independent coefficient tables."""
import csv
from pathlib import Path
from grid_triangular_decode import max_cycles

def read(path):
    with path.open() as f:
        return [tuple(map(int,row)) for row in list(csv.reader(f))[1:]]

def plus_one(values,mask):
    out=[]
    for c in reversed(values):
        out=[(c+(out[0] if out else 0))&mask]+[(a+b)&mask for a,b in zip(out,out[1:])]+out[-1:]
    return out

root=Path(__file__).resolve().parent
m=(1<<32)-1
n=15
ordinary=[[0]*197 for _ in range(225)]
for i,j,z in read(root/'grid-15-mod32.csv'):ordinary[i][j]=z
polys=[plus_one(p,m) for p in ordinary]
rank=list(zip(*(plus_one(p,m) for p in zip(*polys))))
entries=read(root/'grid-15-low-components-test.csv')
assert len(entries)==sum(max_cycles(224-i)+1 for i in range(225))
assert all(rank[i][j]==z for i,j,z in entries)
print('15 by 15: every low-component test entry agrees with the full independently decoded ordinary table:',len(entries))
odd={(i,j) for i,j,z in read(root/'grid-16-mirror-rank-mod2.csv') if z==1}
large=read(root/'grid-16-low-components-mod32.csv')
assert len(large)==sum(max_cycles(255-i)+1 for i in range(64))==12551
assert all(z%2==int((i,j) in odd) for i,j,z in large)
assert len({(i,j) for i,j,z in large})==len(large)
print('16 by 16: all 12551 computed residues agree in parity with the reflection transfer')
