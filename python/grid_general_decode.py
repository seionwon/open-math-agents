"""Decode an exact signed slice T(x,k) or T(k,y) from cyclic-limb evaluations."""
import argparse
import csv
from math import gcd
from pathlib import Path
from grid_coefficients import translate_minus_one

def bound(n,axis,k):
    e=2*n*(n-1)
    other=(n-1)**2 if axis=='x' else n*n-1
    deg=n*n-1 if axis=='x' else (n-1)**2
    bits=e+other*(max(1,abs(k-1))-1).bit_length()
    return deg,bits,64*((bits+2+63)//64)

def decode(paths):
    shape=None
    sample=[]
    x=0
    product=1
    for path in paths:
        header,hexadecimal=path.read_text().strip().splitlines()
        ns,axis,ks,bs,ls=header.split()
        n,k,b,l=map(int,(ns,ks,bs,ls))
        if axis not in ('x','y') or not 1<=n<=16 or l<2:
            raise ValueError('invalid slice coordinates')
        if shape not in (None,(n,axis,k,b)):
            raise ValueError('mismatched sample headers')
        shape=n,axis,k,b
        full=(1<<(64*l))-1
        mod=full//((1<<64)-1)
        residue=int(hexadecimal,16)
        if not 0<=residue<full or gcd(product,mod)!=1:
            raise ValueError('invalid or noncoprime sample')
        x+=product*(((residue-x)*pow(product,-1,mod))%mod)
        product*=mod
        sample.append((residue,full))
    if shape is None:raise ValueError('no residues')
    n,axis,k,b=shape
    deg,bits,digit=bound(n,axis,k)
    if b!=digit or product.bit_length()<=b*(deg+1)+1:
        raise ValueError('CRT product does not certify a balanced reconstruction')
    if x>product//2:x-=product
    if any(x%mod!=res for res,mod in sample):
        raise ValueError('full modular checks do not agree')
    base=1<<b
    half=base//2
    coeff=[]
    for i in range(deg+1):
        v=(x+half)%base-half
        if abs(v)>1<<bits:
            raise ValueError('coefficient exceeds the rank-nullity bound')
        coeff.append(v)
        x=(x-v)//base
    if x or coeff[-1]!=1:
        raise ValueError('wrong degree or leading coefficient')
    ordinary=translate_minus_one(coeff)
    if k>=0 and min(ordinary)<0:
        raise ValueError('ordinary Tutte polynomial must be nonnegative at this slice')
    return n,axis,k,coeff,ordinary

def compare(path,axis,k,coeffs):
    expected=[0]*len(coeffs)
    with path.open() as f:
        for r in csv.DictReader(f):
            i,j,c=(int(r[key]) for key in ('x_degree','y_degree','coefficient'))
            if axis=='x':expected[i]+=c*k**j
            else:expected[j]+=c*k**i
    if expected!=coeffs:raise ValueError('disagreement with direct bivariate expansion')

def run(output,paths,reference=None):
    n,axis,k,shifted,ordinary=decode(paths)
    if reference:compare(reference,axis,k,ordinary)
    with output.open('w',newline='') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(('degree','shifted_coefficient','tutte_coefficient'))
        w.writerows((i,c,a) for i,(c,a) in enumerate(zip(shifted,ordinary)))
    print(n,axis,'fixed',k,'degree',len(ordinary)-1,'nonzero ordinary coefficients',sum(c!=0 for c in ordinary))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path);p.add_argument('samples',nargs='+',type=Path)
    p.add_argument('--compare',type=Path)
    a=p.parse_args();run(a.output,a.samples,a.compare)
