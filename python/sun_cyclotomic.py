"""Exact certificates for fixed coefficients in Sun's partition polynomial inequality.

Requires python-flint. Run: python sun_cyclotomic.py 0 30 output-directory
"""
import argparse
from functools import cache
from math import factorial, gcd, lcm
from pathlib import Path
import json
from time import monotonic

from flint import fmpq_poly as Poly, fmpz_poly

X = Poly([0, 1])
ONE = Poly([1])
ZERO = Poly([])

@cache
def family(k):
    denominator = ONE
    for j in range(1,k+1):
        denominator *= 1-X**j
    numerator = ONE if k==1 else X**k
    reconstructed = ZERO
    waves = {}
    for d in range(1,k+1):
        e = k//d
        phi = Poly(fmpz_poly.cyclotomic(d))
        factor = phi**e
        complement, remainder = divmod(denominator, factor)
        assert not remainder
        common, inverse, _ = complement.xgcd(factor)
        assert common == ONE
        partial = numerator*inverse % factor
        multiplier, remainder = divmod(1-X**d,phi)
        assert not remainder
        scaled = partial*multiplier**e
        joint, remainder = divmod(denominator,(1-X**d)**e)
        assert not remainder
        reconstructed += scaled*joint
        assert scaled.degree() < d*e
        classes=[]
        for r in range(d):
            variable=(X-r)/d
            val=ZERO
            for j in range(e):
                a=scaled[r+d*j]
                if not a:
                    continue
                term=ONE
                for t in range(1,e):
                    term *= variable-j+t
                val += term*(a/factorial(e-1))
            classes.append(val)
        waves[d]=classes
    assert reconstructed == numerator
    return waves

@cache
def shifted(k,d,s,r):
    return family(k)[d][(2*r+s)%d](2*X+s)

def groups(i, middle_shift=0):
    """Collect polynomials by pairwise period in n, retaining every residue."""
    out={}
    for k in range(1,i+2):
        ell=i+2-k
        for d in family(k):
            for e in family(ell):
                h=lcm(d,e)
                h//=gcd(h,2)
                if h not in out:
                    out[h]=[ZERO]*h
                for r in range(h):
                    dk=r%(d//gcd(d,2)); er=r%(e//gcd(e,2))
                    out[h][r] += shifted(k,d,middle_shift,dk)*shifted(ell,e,middle_shift,er) - shifted(k,d,middle_shift-1,dk)*shifted(ell,e,middle_shift+1,er)
    return out

def lower_bound(out, offset=0):
    lower=ZERO
    for polys in out.values():
        if offset:
            polys=[f(X+offset) for f in polys]
        if len(polys)==1:
            lower+=polys[0]
        else:
            degree=max(p.degree() for p in polys)
            lower+=Poly([min(p[j] for p in polys) for j in range(degree+1)])
    return lower

def certify_tail(out):
    lower=lower_bound(out)
    if not lower:
        assert all(not p for row in out.values() for p in row)
        return 1,lower
    assert lower.leading_coefficient()>0
    def good(n):
        return min(lower(X+n))>=0
    hi=1
    while not good(hi):
        hi*=2
    lo=0
    while hi-lo>1:
        mid=(lo+hi)//2
        if good(mid):hi=mid
        else:lo=mid
    return hi,lower

def direct_counts(i,maxn):
    """Counts p(m,k) by removing one part of size 1 from the conjugate model."""
    cap=2*maxn+1
    rows=[[0]*(cap+1) for _ in range(i+2)]
    rows[0][0]=1
    for k in range(1,i+2):
        for m in range(1,cap+1):
            rows[k][m]=rows[k-1][m-1]+(rows[k][m-k] if m>=k else 0)
    return [sum(rows[k][2*n]*rows[i+2-k][2*n]-rows[k][2*n-1]*rows[i+2-k][2*n+1]
                for k in range(1,i+2)) for n in range(1,maxn+1)]

def certify(i,folder):
    clock=monotonic()
    out=groups(i)
    threshold,lower=certify_tail(out)
    maxn=max(threshold-1,2*i+8)
    direct=direct_counts(i,maxn)
    for n,x in enumerate(direct,1):
        assert x==sum(f[n%h](n) for h,f in out.items())
        assert x>=0
    shifted_lower=lower(X+threshold)
    assert all(a>=0 for a in shifted_lower)
    record=dict(degree=i,tail_from=threshold,periods=sorted(out),lower=[str(x) for x in lower],
                shifted_lower=[str(x) for x in shifted_lower],direct_through=maxn,
                minimum_direct=min(direct),first_positive=next((j for j,x in enumerate(direct,1) if x>0),None),
                direct_last=str(direct[-1]))
    (folder/f'degree-{i}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(i,threshold,maxn,len(out),sum(out),round(monotonic()-clock,2),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first',type=int); parser.add_argument('last',type=int);parser.add_argument('output',type=Path)
    args=parser.parse_args();args.output.mkdir(exist_ok=True,parents=True)
    for i in range(args.first,args.last+1):
        if (Path(__file__).resolve().parent/'quota-stop').exists():break
        certify(i,args.output)
