"""Turn sparse Tutte coefficient CSVs into a self-contained Wolfram Language package."""
import argparse
import csv
from pathlib import Path
import re

def mono(i,j,c):
    xs=[] if c==1 and (i or j) else [str(c)]
    for x,k in (('x',i),('y',j)):
        if k: xs.append(x if k==1 else f'{x}^{k}')
    return '*'.join(xs)

def decode(s):
    # Independent grammar check and round trip of every emitted monomial.
    c=1;i=j=0
    for f in s.split('*'):
        if f.isdigit():
            c*=int(f)
        else:
            m=re.fullmatch(r'([xy])(?:\^([1-9][0-9]*))?',f)
            assert m, f
            k=int(m[2] or '1')
            if m[1]=='x': i+=k
            else: j+=k
    return i,j,c

def write(folder,side,dest):
    with dest.open('w') as out:
        out.write('BeginPackage["OpenGridTutte`"]\n')
        out.write('OpenGridPolynomial::usage = "OpenGridPolynomial[n,x,y] gives the exact Tutte polynomial or its value for the open square grid on n by n vertices.";\n')
        for n in range(1,side+1):
            with (folder/f'tutte-{n}.csv').open() as f:
                terms=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
            out.write(f'OpenGridPolynomial[{n},x_,y_] := (\n')
            chunks=[]
            for i,j,c in terms:
                z=mono(i,j,c)
                assert decode(z)==(i,j,c)
                chunks.append(z)
            out.write(' +\n'.join(' + '.join(chunks[i:i+8]) for i in range(0,len(chunks),8)))
            out.write('\n);\n')
        out.write('EndPackage[]\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder',type=Path); ap.add_argument('side',type=int); ap.add_argument('output',type=Path)
    a=ap.parse_args(); write(a.folder,a.side,a.output)
