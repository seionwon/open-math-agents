"""Unpack exact frontier values and verify square-grid Tutte coefficient tables."""
import argparse
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

def unpack(path, side, block, bits):
    width = bits//8
    if bits % 8:
        raise ValueError("this decoder expects a byte-aligned digit")
    number = int(path.read_text().strip(),16)
    raw = number.to_bytes((side*side+1)*block*width,"little")
    return [[int.from_bytes(raw[(j*(side*side+1)+i)*width:(j*(side*side+1)+i+1)*width],"little")
             for j in range(block)] for i in range(side*side+1)]

def interpolation_matrix(count):
    rows=[]
    for t in range(1,count+1):
        a=[Fraction(1)]
        for s in range(1,count+1):
            if s==t: continue
            new=[Fraction(0)]*(len(a)+1)
            for j,c in enumerate(a):
                new[j]-=c*s/(t-s); new[j+1]+=c/(t-s)
            a=new
        rows.append(a)
    denominator=factorial(count-1)
    return denominator,[[int(a[j]*denominator) for a in rows] for j in range(count)]

def decode(side, block, bits, files):
    data=[unpack(f,side,block,bits) for f in files]
    degree=(side-1)**2
    if len(files)*block<=degree: raise ValueError("too few interpolation samples")
    scale,weights=interpolation_matrix(len(data))
    result=[]
    for i in range(side*side+1):
        row=[]
        for j in range(len(data)*block):
            num=sum(c*v[i][j%block] for c,v in zip(weights[j//block],data))
            q,r=divmod(num,scale)
            assert r==0 and q>=0 and (j<=degree or q==0)
            row.append(q)
        result.append(row[:degree+1])
    assert not any(result.pop())
    return result

def translate_minus_one(row):
    # Horner's rule for f(X-1), in ascending coefficient order.
    a=[]
    for c in reversed(row):
        a=[c-(a[0] if a else 0)]+[a[j-1]-a[j] for j in range(1,len(a))]+(a[-1:] if a else [])
    return a

def to_tutte(rank):
    y_shifted=[translate_minus_one(r) for r in rank]
    return list(map(list,zip(*[translate_minus_one(c) for c in zip(*y_shifted)])))

def ev(row,x):
    out=0
    for c in reversed(row): out=out*x+c
    return out

def eval_table(a,x,y):
    return ev([ev(row,y) for row in a],x)

def tree_count(side):
    # Matrix-tree theorem, exact Bareiss elimination on a Laplacian cofactor.
    n=side*side-1
    if not n:return 1
    a=[[0]*n for _ in range(n)]
    for u in range(n):
        y,x=divmod(u,side)
        for xx,yy in [(x-1,y),(x+1,y),(x,y-1),(x,y+1)]:
            if 0<=xx<side and 0<=yy<side:
                a[u][u]+=1; v=yy*side+xx
                if v<n:a[u][v]=-1
    prev=1
    for k in range(n-1):
        pivot=a[k][k]
        for i in range(k+1,n):
            f=a[i][k]
            for j in range(k+1,n):
                a[i][j]=(a[i][j]*pivot-f*a[k][j])//prev
        prev=pivot
    return a[-1][-1]

def ising(side,y):
    # Independent 2-state Potts transfer by a Kronecker product of [[y,1],[1,y]].
    w=1<<side; hpow=[y**(side-1-((i^(i>>1))&((w>>1)-1)).bit_count()) for i in range(w)]
    a=hpow[:]
    for _ in range(1,side):
        for k in range(side):
            s=1<<k
            for lo in range(0,w,2*s):
                for i in range(lo,lo+s):
                    p,q=a[i],a[i+s];a[i],a[i+s]=y*p+q,p+y*q
        a=[p*h for p,h in zip(a,hpow)]
    return sum(a)

def verify(n,rank,tutte):
    e=2*n*(n-1);v=n*n
    assert all(c>=0 for row in tutte for c in row)
    assert eval_table(tutte,1,1)==tree_count(n)
    assert eval_table(tutte,2,2)==2**e
    assert eval_table(tutte,-1,-1)==(-2)**(n-1)
    for m in range(e+1):
        # An A with parameters (i,j) has m=(v-1)+j-i edges.
        assert sum(row[j] for i,row in enumerate(rank) if 0<=(j:=m-v+1+i)<len(row))==comb(e,m)
    for y in [-3,-1,0,2,3,5]:
        z=y-1
        val=eval_table(tutte,1+Fraction(2,z),y)*2*z**(v-1)
        assert val==ising(n,y)
    known={11:346313146717553242010970025925899569357163102857235411087472918271870994016256,
           12:545970431400853984599074182927009347043015528237735716870798525852987071373589503117526536192}
    if n in known: assert 2*eval_table(tutte,3,3)==known[n]
    return sum(c!=0 for row in tutte for c in row)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("side",type=int);parser.add_argument("block",type=int);parser.add_argument("bits",type=int)
    parser.add_argument("output",type=Path);parser.add_argument("files",type=Path,nargs="+")
    args=parser.parse_args();r=decode(args.side,args.block,args.bits,args.files);t=to_tutte(r)
    terms=verify(args.side,r,t)
    with args.output.open('w') as f:
        f.write("x_degree,y_degree,coefficient\n")
        for i,row in enumerate(t):
            for j,c in enumerate(row):
                if c:f.write(f"{i},{j},{c}\n")
    print(args.side,terms,"nonzero coefficients; edge layers, tree cofactor, lattice signs and six Ising specializations verified")
