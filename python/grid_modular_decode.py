"""Reconstruct the bivariate open-grid Tutte polynomial modulo 2^32."""
import argparse
import csv
from pathlib import Path

MASK=(1<<32)-1

def gf_rem(a,b):
    while a and a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a

def gf_gcd(a,b):
    while b:a,b=b,gf_rem(a,b)
    return a

def gf_times(a,b):
    v=0
    while b:
        if b&1:v^=a
        b>>=1;a<<=1
    return v

def gf_inverse(a,m):
    r,s=m,gf_rem(a,m)
    u,v=0,1
    while s:
        q=0;t=r
        while t and t.bit_length()>=s.bit_length():
            d=t.bit_length()-s.bit_length();q^=1<<d;t^=s<<d
        r,s=s,t;u,v=v,u^gf_times(q,v)
    if r!=1:raise ValueError('noncoprime interpolation polynomials')
    return gf_rem(u,m)

def mask_of(poly):
    return sum((v&1)<<i for i,v in enumerate(poly))

def modulus(degree,mask):
    return [(mask>>i)&1 for i in range(degree)]+[1]

def mul(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return [x&MASK for x in c]

def rem(a,m):
    if not m or m[-1]!=1:raise ValueError('a monic divisor is needed')
    r=list(a)
    ix=[(i,x) for i,x in enumerate(m[:-1]) if x]
    while len(r)>=len(m):
        c=r.pop()
        if c:
            d=len(r)-len(m)+1
            for i,x in ix:r[i+d]=(r[i+d]-c*x)&MASK
    return r+[0]*(len(m)-1-len(r))

def inv(a,m):
    b=gf_inverse(mask_of(a),mask_of(m))
    v=[(b>>i)&1 for i in range(len(m)-1)]
    for _ in range(5):
        t=rem(mul(a,v),m)
        t=[((2 if i==0 else 0)-x)&MASK for i,x in enumerate(t)]
        v=rem(mul(v,t),m)
    if rem(mul(a,v),m)!=[1]+[0]*(len(m)-2):raise ArithmeticError('Hensel inverse check failed')
    return v

class Interpolation:
    def __init__(self,degree,masks):
        self.stages=[]
        product=[1]
        for mask in masks:
            m=modulus(degree,mask)
            self.stages.append((product,m,inv(rem(product,m),m)))
            product=mul(product,m)
        self.degree=len(product)-1
    def run(self,residues):
        if len(residues)!=len(self.stages):raise ValueError('incomplete CRT input')
        result=[]
        for values,(p,m,vi) in zip(residues,self.stages):
            if len(values)!=len(m)-1:raise ValueError('invalid coefficient vector')
            delta=[(x-y)&MASK for x,y in zip(values,rem(result,m))]
            lift=mul(p,rem(mul(delta,vi),m))
            result+=([0]*(len(lift)-len(result)))
            result=[(x+y)&MASK for x,y in zip(result,lift)]
        if any(rem(result,m)!=list(q) for q,(_,m,_) in zip(residues,self.stages)):
            raise ArithmeticError('an interpolation residue does not agree')
        return result

def x_moduli(d,required):
    masks=[0]
    for bits in (3,4,5):
        if len(masks)*d>=required:break
        for mask in range(1,1<<min(d,12),2):
            if mask.bit_count()!=bits:continue
            if all(gf_gcd((1<<d)|mask,(1<<d)|v)==1 for v in masks):
                masks.append(mask)
                if len(masks)*d>=required:return masks
    if len(masks)*d<required:raise ValueError('too few coprime x moduli')
    return masks

def y_moduli(d,required):
    values=[]
    for mask in sorted(range(1,1<<d,2),key=lambda k:(k.bit_count(),k)):
        p=(1<<d)|mask
        if any(not gf_rem(p,f) for deg in range(1,d//2+1) for f in range(1<<deg,1<<(deg+1))):
            continue
        values.append(mask)
        if len(values)*d>=required:return values
    raise ValueError('too few irreducible y moduli')

def specs(n):
    nx=n*n if n==15 else min(n*n,64 if n==16 else 16)
    ny=8
    return nx,ny,x_moduli(nx,n*n),y_moduli(ny,(n-1)**2+1)

def shift_minus_one(a):
    out=[]
    for c in reversed(a):
        out=[(c-(out[0] if out else 0))&MASK]+[(out[j-1]-out[j])&MASK for j in range(1,len(out))]+out[-1:]
    return out

def recover(n,folder):
    nx,ny,xm,ym=specs(n)
    xcrt,ycrt=Interpolation(nx,xm),Interpolation(ny,ym)
    blocks=[]
    for a in xm:
        parts=[]
        for b in ym:
            path=folder/f'r-{a}-{b}.txt'
            lines=path.read_text().splitlines()
            if tuple(map(int,lines[0].split()))!=(n,nx,a,ny,b):raise ValueError(f'bad header in {path}')
            payload=[[int(s,16) for s in row.split()] for row in lines[1:]]
            if len(payload)!=ny or any(len(row)!=nx or any(not 0<=c<=MASK for c in row) for row in payload):
                raise ValueError(f'bad payload in {path}')
            parts.append(payload)
        blocks.append([ycrt.run([[q[j][i] for j in range(ny)] for q in parts]) for i in range(nx)])
    dx,dy=n*n-1,(n-1)**2
    if any(any(row[dy+1:]) for block in blocks for row in block):raise ValueError('unexpected high y degree')
    by_y=[xcrt.run([[block[i][j] for i in range(nx)] for block in blocks]) for j in range(dy+1)]
    if any(any(row[dx+1:]) for row in by_y):raise ValueError('unexpected high x degree')
    rank=list(map(list,zip(*(row[:dx+1] for row in by_y))))
    tmp=[shift_minus_one(row) for row in rank]
    ordinary=list(map(list,zip(*(shift_minus_one(row) for row in zip(*tmp)))))
    return rank,ordinary

def compare(full,ordinary):
    expected=[[0]*len(ordinary[0]) for _ in ordinary]
    with full.open() as f:
        for r in csv.DictReader(f):
            i,j,c=(int(r[k]) for k in ('x_degree','y_degree','coefficient'))
            expected[i][j]=c&MASK
    if expected!=ordinary:raise ValueError('bivariate coefficients differ from the exact polynomial')

def write(n,folder,path,reference=None,decoder=recover):
    from math import comb
    rank,ordinary=decoder(n,folder)
    e,v=2*n*(n-1),n*n
    totals=[0]*(e+1)
    for i,row in enumerate(rank):
        for j,c in enumerate(row):
            k=v-1-i+j
            if not 0<=k<=e:
                if c:raise ValueError('invalid rank-nullity support')
            else:totals[k]=(totals[k]+c)&MASK
    if totals!=[comb(e,k)&MASK for k in range(e+1)]:raise ValueError('edge layer check failed')
    if reference:compare(reference,ordinary)
    with path.open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('x_degree','y_degree','coefficient_mod_2_32'))
        out.writerows((i,j,c) for i,row in enumerate(ordinary) for j,c in enumerate(row) if c)
    print(f'{n} by {n}: {sum(c!=0 for row in ordinary for c in row)} nonzero coefficient residues, all {e+1} edge layers verified.',flush=True)
    return rank,ordinary

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int);p.add_argument('folder',type=Path);p.add_argument('csv',type=Path)
    p.add_argument('--compare',type=Path)
    a=p.parse_args();write(a.side,a.folder,a.csv,a.compare)
