"""Recover one exact univariate Tutte specialization from cyclic-limb residues."""
import argparse
import csv
from math import comb,gcd
from pathlib import Path

from grid_coefficients import translate_minus_one,tree_count

def unpack(paths):
    seen=set()
    shape=None
    packed=0
    product=1
    checks=[]
    for path in paths:
        header,value=path.read_text().splitlines()
        ns,mode,bs,ls=header.split()
        n,b,length=map(int,(ns,bs,ls))
        if mode not in ('connected','forests') or n<1 or length<2 or b%64:
            raise ValueError('malformed specialization header')
        if shape is not None and shape!=(n,mode,b):
            raise ValueError('residues correspond to different specializations')
        shape=n,mode,b
        if length in seen:
            raise ValueError('duplicate modulus')
        seen.add(length)
        full=(1<<(64*length))-1
        modulus=full//((1<<64)-1)
        residue=int(value,16)
        if not 0<=residue<full or gcd(product,modulus)!=1:
            raise ValueError('invalid residue or overlapping repunit factors')
        packed+=product*(((residue-packed)*pow(product,-1,modulus))%modulus)
        product*=modulus
        checks.append((full,residue))
    if not shape:
        raise ValueError('no inputs')
    n,mode,b=shape
    e,v=2*n*(n-1),n*n
    degree=(n-1)**2 if mode=='connected' else v-1
    if b<=e or product.bit_length()<=b*(degree+1):
        raise ValueError('the combined modulus does not certify the coefficient bound')
    if any(packed%full!=residue for full,residue in checks):
        raise ValueError('the unused common factor gives an inconsistent residue')
    mask=(1<<b)-1
    coefs=[]
    for i in range(degree+1):
        value=packed&mask
        edges=(v-1+i) if mode=='connected' else (v-1-i)
        if value>comb(e,edges):
            raise ValueError('a subgraph count exceeds its entire edge-size layer')
        coefs.append(value)
        packed>>=b
    if packed or coefs[-1]!=1 or coefs[0]!=tree_count(n):
        raise ValueError('degree, leading coefficient, or spanning-tree cofactor disagrees')
    if n>=2 and coefs[-2]!=e:
        raise ValueError('one-edge or one-edge-deletion layer disagrees')
    if mode=='forests' and n>=3:
        for edges in range(2,5):
            expected=comb(e,edges)-((n-1)**2 if edges==4 else 0)
            if coefs[degree-edges]!=expected:
                raise ValueError('small forests disagree with the elementary cycle counts')
    ordinary=translate_minus_one(coefs)
    if min(ordinary)<0 or sum(ordinary)!=coefs[0]:
        raise ValueError('invalid ordinary Tutte specialization')
    return n,mode,coefs,ordinary

def compare(table,mode,ordinary):
    direct=[0]*len(ordinary)
    with table.open() as f:
        for row in csv.DictReader(f):
            i,j,c=(int(row[k]) for k in ('x_degree','y_degree','coefficient'))
            direct[j if mode=='connected' else i]+=c
    if direct!=ordinary:
        raise ValueError('specialization disagrees with the expanded bivariate table')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('samples',nargs='+',type=Path)
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    n,mode,counts,ordinary=unpack(a.samples)
    if a.compare:compare(a.compare,mode,ordinary)
    with a.output.open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('degree','subgraph_count','tutte_coefficient'))
        out.writerows((i,x,y) for i,(x,y) in enumerate(zip(counts,ordinary)))
    print(f'{n}x{n} {mode}: degree {len(counts)-1}, {sum(counts)} spanning subgraphs in total')
