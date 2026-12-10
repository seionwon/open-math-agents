"""Exact coordinate-recovery means for the full cube with its top two weight layers deleted."""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from math import comb
from pathlib import Path


def in_basis(x,basis):
    for pivot in sorted(basis,reverse=True):
        if x>>pivot&1:x^=basis[pivot]
    return x==0


def span_profile(vectors):
    basis={}
    for x in vectors:
        while x:
            pivot=x.bit_length()-1
            if pivot not in basis:
                basis[pivot]=x
                break
            x^=basis[pivot]
    return len(basis),in_basis(1,basis)


def gaussians(n):
    table=[[1]]
    for d in range(1,n+1):
        prev=table[-1]
        table.append([1]+[prev[r-1]+(1<<r)*prev[r] for r in range(1,d)]+[1])
    def get(d,r):return table[d][r] if 0<=r<=d else 0
    return get


def excluded_types(n,defect):
    # Record subfamily size, its span dimension, and multiplicity only
    # when the distinguished unit is absent from that span.
    top=(1<<n)-1
    types=Counter()
    if defect==0:
        types[0,0]=1
    elif defect==1:
        types[0,0]=types[1,1]=1
    else:
        for full in (0,1):
            for exceptional in (0,1):
                fixed=([top] if full else [])+([top^1] if exceptional else [])
                other=[]
                for t in range(n):
                    rank,has_target=span_profile(fixed+other)
                    if not has_target:types[full+exceptional+t,rank]+=comb(n-1,t)
                    if t+1<n:other.append(top^(1<<(t+1)))
    return types


def mean(n,defect):
    assert n>=3 and defect in (0,1,2)
    deleted=(0,1,n+1)[defect]
    B=(1<<n)-deleted
    types=excluded_types(n,defect)
    gaussian=gaussians(n)
    mob=[1]*(n+1)
    for d in range(2,n+1):mob[d]=mob[d-1]*(1-(1<<(d-1)))
    numerators=Counter()
    for r in range(n):
        moments=[0]*(deleted+1)
        for (size,h),mult in types.items():
            if h<=r:
                moments[size]+=mult*(gaussian(n-h,r-h)-gaussian(n-h-1,r-h-1))
        # If c_s spaces contain exactly s deleted words then the j-th
        # binomial moment is sum_s binom(s,j)c_s.
        counts=[0]*(deleted+1)
        for s in range(deleted,-1,-1):
            counts[s]=moments[s]-sum(comb(j,s)*counts[j] for j in range(s+1,deleted+1) if counts[j])
        assert all(v>=0 for v in counts)
        assert sum(counts)==gaussian(n,r)-gaussian(n-1,r-1)
        for s,count in enumerate(counts):
            if count:
                denominator=B-(1<<r)+s
                assert 0<denominator<=B and s<=(1<<r)
                numerators[denominator]+=count*mob[n-r]
    result=sum((Fraction(v,k) for k,v in numerators.items() if v),Fraction(0))*B
    if defect in (0,1):assert result==Fraction(n*B,B-1)
    return result, len(numerators)


def run(dimensions,target,small):
    # Disable the conversion guard only for exact integers this calculation creates.
    import sys
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    reference={}
    if small is not None:
        with small.open() as f:
            for row in csv.DictReader(f):
                reference[int(row['dimension']),int(row['sparsity'])]=Fraction(int(row['mean_numerator']),int(row['mean_denominator']))
    with target.open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('dimension','sparsity','mean_numerator','mean_denominator','distinct_denominators',
                      'relative_gain_over_full_surplus'))
        for n in dimensions:
            if Path('quota-stop').exists():return
            for defect in (0,1):
                result,_=mean(n,defect)
                if (n,n-defect) in reference:assert result==reference[n,n-defect]
            value,terms=mean(n,2)
            if (n,n-2) in reference:assert value==reference[n,n-2]
            surplus=Fraction(n,(1<<n)-1)
            gain=1-(value-n)/surplus
            out.writerow((n,n-2,value.numerator,value.denominator,terms,format(float(gain),'.12g')))
            f.flush()
            print(n,'denominator bits',value.denominator.bit_length(),'grouped terms',terms,
                  'gain as fraction of full-ball surplus',float(gain),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',type=Path);parser.add_argument('dimensions',nargs='+',type=int)
    parser.add_argument('--small',type=Path)
    args=parser.parse_args();run(args.dimensions,args.target,args.small)
