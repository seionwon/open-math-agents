"""Write exact one-variable open-square-grid Tutte polynomials for Mathematica."""
import argparse
import csv
import re
from pathlib import Path

def read_table(path):
    with path.open() as stream:
        data=list(csv.DictReader(stream))
    if [int(row['degree']) for row in data]!=list(range(len(data))):
        raise ValueError('unexpected degree sequence')
    return [int(row['tutte_coefficient']) for row in data]

def horner(coeffs,x):
    total=0
    for c in reversed(coeffs):
        total=total*x+c
    return total

def package(n,where,output):
    header='BeginPackage["OpenGridTutteSlices`"]'
    lines=[header]
    modes=[('forests','OpenGridForestPolynomial','x'),('connected','OpenGridConnectedPolynomial','y')]
    for _,fn,var in modes:
        target="T(x,1)" if var=='x' else "T(1,y)"
        lines.append(f'{fn}::usage = "{fn}[n,{var}] gives {target} for an open n by n square grid.";')
    for kind,name,var in modes:
        coefs=read_table(where/f'grid-{n}-{kind}.csv')
        definition=f'{name}[{n},{var}_] := FromDigits[{{\n'+',\n'.join(map(str,reversed(coefs)))+'\n},'+var+'];'
        parsed=list(reversed([int(x) for x in re.findall(r'^([0-9]+),?$',definition,flags=re.M)]))
        if parsed!=coefs:
            raise ValueError('Wolfram coefficient round-trip failed')
        for value in (-1,2):
            x,y=(value,1) if kind=='forests' else (1,value)
            point=where/f'slice-point-{n}-{x}-{y}.csv'
            w,h,s,t,answer=map(int,point.read_text().strip().split(','))
            if (w,h,s,t)!=(n,n,x,y) or horner(parsed,value)!=answer:
                raise ValueError(f'independent evaluation disagrees at {(x,y)}')
        lines.append(definition)
        print(n,kind,'coefficients',len(coefs),'independently checked at -1 and 2')
    lines.append('EndPackage[]')
    output.write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int)
    p.add_argument('directory',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    package(a.side,a.directory,a.output)
