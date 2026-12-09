"""Collect exact Tutte specializations and cross-check against the finite residue certificate."""
import argparse
import csv
from itertools import product
from pathlib import Path
from grid_residue_certificate import read_certificate,value

POINTS=(-5,-1,3,7,11)

def collect(folder,certificate):
    rows={}
    for n in range(1,17):
        path=folder/f'tutte-{n}.csv'
        if path.is_file():
            with path.open() as f: terms=[tuple(map(int,z)) for z in list(csv.reader(f))[1:]]
            for x,y in product(POINTS,repeat=2):
                xp=[x**i for i in range(max(z[0] for z in terms)+1)]
                yp=[y**j for j in range(max(z[1] for z in terms)+1)]
                rows[n,x,y]=sum(c*xp[i]*yp[j] for i,j,c in terms)
        for path in folder.glob(f'grid-point-{n}-*.csv'):
            side,h,x,y,result=map(int,path.read_text().strip().split(','))
            assert side==h==n and x in POINTS and y in POINTS
            if (n,x,y) in rows: assert rows[n,x,y]==result
            rows[n,x,y]=result
    for (n,x,y),result in rows.items():
        assert result%(1<<32)==value(certificate[n],x,y)
        assert (result&-result)==1<<(n-1)
    return rows

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder',type=Path);ap.add_argument('certificate',type=Path);ap.add_argument('output',type=Path)
    args=ap.parse_args(); table=collect(args.folder,read_certificate(args.certificate))
    with args.output.open('w') as f:
        f.write('side,x,y,tutte_value\n')
        for (n,x,y),z in sorted(table.items()):
            f.write(f'{n},{x},{y},{z}\n')
    print('Rows per side:',[sum(k[0]==n for k in table) for n in range(1,17)],'total',len(table))
