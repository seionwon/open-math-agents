"""Recover and cross-check the chromatic and flow polynomials of an open square grid."""
import argparse
import csv
from math import comb
from pathlib import Path
from grid_slice_package import horner

def read(n,axis,folder):
    with (folder/f'grid-{n}-{axis}-fixed-0.csv').open() as stream:
        rows=list(csv.DictReader(stream))
    deg=n*n-1 if axis=='x' else (n-1)**2
    if list(map(lambda r:int(r['degree']),rows))!=list(range(deg+1)):
        raise ValueError('incomplete slice')
    shifted=[int(r['shifted_coefficient']) for r in rows]
    ordinary=[int(r['tutte_coefficient']) for r in rows]
    poly=[c*(-1)**(deg+j) for j,c in enumerate(shifted)]
    if axis=='x':poly.insert(0,0)
    if poly[-1]!=1 or ordinary[-1]!=1 or min(ordinary)<0 or min(shifted)<0:
        raise ValueError('leading term or coefficient sign')
    if ordinary[0]!=0 or horner(poly,1)!=0:
        raise ValueError('connected graph with edges')
    e=2*n*(n-1);cycle=(n-1)**2
    if axis=='x':
        if poly[-4:]!=[-comb(e,3)+cycle,comb(e,2),-e,1] or horner(poly,2)!=2:
            raise ValueError('primal short cycles or two-colorings')
    else:
        es=e-4;triangles=4*(n-2)
        if poly[-3:]!=[comb(es,2)-triangles,-es,1] or horner(poly,2)!=0:
            raise ValueError('dual simple edges, triangles or bipartiteness')
    combined=folder/f'grid-{n}-zero-points.csv'
    points={}
    if combined.exists():
        with combined.open() as stream:
            points={(int(r['x']),int(r['y'])):int(r['tutte_value']) for r in csv.DictReader(stream)}
        if set(points)!={(-2,0),(2,0),(0,-2),(0,2)}:raise ValueError('unexpected fixed points')
    for z in (-2,2):
        x,y=(z,0) if axis=='x' else (0,z)
        path=folder/f'zero-point-{n}-{x}-{y}.csv'
        answer=points.get((x,y))
        if answer is None and (path.exists() or n>=15):
            side,h,px,py,answer=map(int,path.read_text().strip().split(','))
            if (side,h,px,py)!=(n,n,x,y):raise ValueError('independent point coordinates')
        if answer is not None and horner(ordinary,z)!=answer:
            raise ValueError(f'independent evaluation at {(x,y)}')
        q=1-z
        factor=q if axis=='x' else 1
        if horner(poly,q)!=(-1)**deg*factor*horner(ordinary,z):
            raise ValueError('variable conversion')
    return poly,ordinary

def package(n,folder):
    if n<3:raise ValueError('the checks require side >=3')
    pw,tw=read(n,'x',folder);fw,ft=read(n,'y',folder)
    out=folder/f'grid-{n}-chromatic-flow.csv'
    with out.open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(['degree','chromatic_coefficient','flow_coefficient'])
        for j,c in enumerate(pw):
            w.writerow([j,c,fw[j] if j<len(fw) else 0])
    data=[];info=[
      ('OpenGridChromatic','the ordinary chromatic polynomial',pw),
      ('OpenGridFlow','the nowhere-zero flow polynomial',fw),
      ('OpenGridTutteXZero','the Tutte specialization T(x,0)',tw),
      ('OpenGridTutteZeroY','the Tutte specialization T(0,y)',ft)]
    data.append('BeginPackage["OpenGridColorFlow\x60"]')
    for name,meaning,poly in info:
        data.append(f'{name}::usage = "{name}[n,z] gives {meaning} of the open n by n grid.";')
    for name,meaning,poly in info:
        tokens=',\n'.join(map(str,reversed(poly)))
        if list(map(int,tokens.split(',\n')))!=poly[::-1]:raise ValueError('package coefficient round trip')
        data.append(f'{name}[{n},z_] := Fold[z*#1+#2&,0,{{\n{tokens}\n}}];')
    data.append('EndPackage[]')
    (folder/f'OpenGridColorFlow{n}.wl').write_text('\n'.join(data)+'\n')
    print(n,'chromatic degree',len(pw)-1,'flow degree',len(fw)-1,'primal chi(3)',horner(pw,3),'dual chi(3)',3*horner(fw,3),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int);p.add_argument('directory',type=Path)
    args=p.parse_args();package(args.side,args.directory)
