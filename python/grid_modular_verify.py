"""Verify a complete open-grid Tutte table modulo 2^32 against exact independent data."""
import argparse
from csv import DictReader
from math import comb
from pathlib import Path
M=1<<32

def rows(path):
    with path.open() as stream:return list(DictReader(stream))

def load_grid(n,folder):
    matrix=[[0]*((n-1)**2+1) for _ in range(n*n)];seen=set()
    for r in rows(folder/f'grid-{n}-mod32.csv'):
        i,j,z=(int(r[k]) for k in ('x_degree','y_degree','coefficient_mod_2_32'))
        if not (0<=i<n*n and 0<=j<len(matrix[0]) and 0<z<M) or (i,j) in seen:raise ValueError('bad coefficient row')
        seen.add((i,j));matrix[i][j]=z
    return matrix

def horner(coef,x):
    s=0
    for a in reversed(coef):s=(s*x+a)%M
    return s

def verify(n,folder,points,newton):
    A=load_grid(n,folder);d=len(A);k=len(A[0])
    def val(x,y):return horner([horner(row,y) for row in A],x)
    data=[r for r in rows(points) if int(r['side'])==n]
    if len(data)!=25:raise ValueError('expected 25 exact signed evaluations')
    for r in data:
        if val(int(r['x']),int(r['y']))!=int(r['tutte_value'])%M:raise ValueError(('signed point',r))
    new=[r for r in rows(newton) if int(r['side'])==n];memo={}
    if len(new)!=80:raise ValueError('expected 80 Newton coefficients')
    def sample(i,j):
        if (i,j) not in memo:memo[i,j]=val(4*i-1,4*j-1)
        return memo[i,j]
    for r in new:
        i,j=int(r['u_order']),int(r['v_order'])
        diff=sum((-1)**(i+j-u-v)*comb(i,u)*comb(j,v)*sample(u,v)
                 for u in range(i+1) for v in range(j+1))%M
        if diff!=int(r['coefficient_mod_2_32']):raise ValueError(('Newton coefficient',r))
    counts=[]
    for axis,tab in [('x',A),('y',list(zip(*A)))]:
        name='forests' if axis=='x' else 'connected'
        for fixed in (0,1):
            path=folder/(f'grid-{n}-{axis}-fixed-0.csv' if not fixed else f'grid-{n}-{name}.csv')
            if not path.exists():path=folder/f'grid-{n}-{axis}-fixed-{fixed}.csv'
            rr=rows(path)
            if [int(r['degree']) for r in rr]!=list(range(len(tab))):raise ValueError('specialization degrees')
            want=[int(r['tutte_coefficient'])%M for r in rr]
            if [horner(row,fixed) for row in tab]!=want:raise ValueError((axis,fixed))
            counts.append(len(rr))
    print(n,'by',n,';',sum(v!=0 for row in A for v in row),'nonzero residues;',len(data),'signed points;',
          len(new),'Newton coefficients;',sum(counts),'exact one-variable coefficients; spanning trees mod 2^32',val(1,1))
    return A

def companion(n,A,path):
    # The rows are polynomial coefficients in y, and are then the coefficients in x.
    lines=['BeginPackage["OpenGridTutteMod32`"]',
           'OpenGridTutteMod32::usage = "OpenGridTutteMod32[n,x,y] gives the complete Tutte polynomial modulo 2^32. Integer inputs return a residue; symbolic inputs return the coefficient representative.";']
    compressed=[]
    for i,row in enumerate(A):
        k=len(row)
        while k and row[k-1]==0:k-=1
        compressed.append('{'+','.join(str(x) for x in row[:k])+'}')
    lines+=['Begin["`Private`"]',f'grid{n} = {{'+',\n'.join(compressed)+'};',
            f'OpenGridTutteMod32[{n},x_Integer,y_Integer] := Fold[Mod[#1*x+#2,2^32]&,0,Reverse[Fold[Mod[#1*y+#2,2^32]&,0,Reverse[#]]& /@ grid{n}]];',
            f'OpenGridTutteMod32[{n},x_,y_] := FromDigits[Reverse[FromDigits[Reverse[#],y]& /@ grid{n}],x];',
            'End[]','EndPackage[]']
    path.write_text('\n'.join(lines)+'\n')
    import re
    payload=path.read_text().split(f'grid{n} = {{',1)[1].split('};',1)[0]
    assert [([int(z) for z in s.split(',')] if s else []) for s in re.findall(r'\{([0-9,]*)\}',payload)]==[
        list(row[:max((i+1 for i,x in enumerate(row) if x),default=0)]) for row in A]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int);p.add_argument('directory',type=Path)
    p.add_argument('signed_points',type=Path);p.add_argument('newton_coefficients',type=Path)
    p.add_argument('--wolfram',type=Path);a=p.parse_args()
    mat=verify(a.side,a.directory,a.signed_points,a.newton_coefficients)
    if a.wolfram:companion(a.side,mat,a.wolfram)
