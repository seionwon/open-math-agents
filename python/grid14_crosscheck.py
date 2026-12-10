"""Cross-check a recovered open-square polynomial against independent earlier calculations."""
from pathlib import Path
import argparse
import csv
from grid_coefficients import eval_table
from grid_residue_certificate import read_certificate, signed_polynomial

def compare(path,side,past,certificate):
    v,e=side**2,2*side*(side-1)
    with path.open() as f:
        table=[tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    d=[[0]*((side-1)**2+1) for _ in range(v)]
    for i,j,c in table:
        if c<=0 or d[i][j]:
            raise ValueError(f'unexpected coefficient at {i},{j}')
        d[i][j]=c
    assert max(i for i,j,c in table)==v-1
    assert max(j for i,j,c in table)==e-v+1
    cases={}
    for source in past.glob(f'grid-point-{side}-*.csv'):
        w,h,x,y,t=map(int,source.read_text().strip().split(','))
        assert w==h==side and (x,y) not in cases
        cases[x,y]=t
    assert len(cases)==25
    for (x,y),t in cases.items():
        assert eval_table(d,x,y)==t, (x,y)
    signed_polynomial(path,read_certificate(certificate)[side])
    print(f'{side} by {side}: {len(table)} positive monomials, degrees {v-1} and {e-v+1}')
    print('25 independently calculated integer values, 80 Newton nodes and 6 additional signed congruences match.')
    for x,y in ((1,1),(2,1),(1,2),(2,0),(0,2),(-1,-1)):
        print(f'T({x},{y})={eval_table(d,x,y)}')
    print(f'Range of coefficient decimal lengths: 1 to {max(len(str(c)) for _,_,c in table)}')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('csv',type=Path)
    p.add_argument('side',type=int)
    p.add_argument('previous_points',type=Path)
    p.add_argument('newton_certificate',type=Path)
    a=p.parse_args()
    compare(a.csv,a.side,a.previous_points,a.newton_certificate)
