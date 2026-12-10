"""Coefficientwise enclosures for Sun coefficients, with no pair-period enumeration."""
from functools import cache
from pathlib import Path
import argparse,json,sys
from time import monotonic
from math import gcd
from sun_cyclotomic import Poly, family, direct_counts, X, ZERO

def abs_poly(f):
    return Poly([abs(x) for x in f])

@cache
def enclosures(k):
    waves=family(k)
    values={}
    for s in (-1,0,1):
        smooth=ZERO
        error=ZERO
        for d,row in waves.items():
            if d<=2:
                smooth+=row[s%d](2*X+s)
                continue
            polynomials=[row[r](2*X+s) for r in range(s%gcd(2,d),d,gcd(2,d))]
            degree=max(f.degree() for f in polynomials)
            error+=Poly([max(abs(f[u]) for f in polynomials) for u in range(degree+1)])
        values[s]=smooth,error,abs_poly(smooth)
    # The certificate needs only the six enclosing polynomials afterwards.
    family.cache_clear()
    return values

def lower_polynomial(i):
    result=ZERO
    for k in range(1,i+2):
        ell=i+2-k
        for s,t,sgn in ((0,0,1),(-1,1,-1)):
            a,e,aa=enclosures(k)[s]
            b,f,bb=enclosures(ell)[t]
            result+=sgn*a*b - aa*f - bb*e - e*f
    return result

def certify(i,path):
    start=monotonic();low=lower_polynomial(i)
    def positive(n):
        return all(x>=0 for x in low(X+n))
    hi=1;lo=0
    assert not low or low.leading_coefficient()>0
    while not positive(hi):hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if positive(mid):hi=mid
        else:lo=mid
    maxn=max(2*i+8,hi-1)
    actual=direct_counts(i,maxn)
    assert all(a>=0 and a>=low(n) for n,a in enumerate(actual,1))
    record={'degree':i,'tail_from':hi,'direct_through':maxn,'minimum_direct':min(actual),'direct_last':str(actual[-1]),'lower':[str(x) for x in low]}
    (path/f'degree-{i}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(i,hi,maxn,round(monotonic()-start,3),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('first',type=int);p.add_argument('last',type=int);p.add_argument('output',type=Path)
    args=p.parse_args();args.output.mkdir(exist_ok=True,parents=True)
    for i in range(args.first,args.last+1):
        if (Path(__file__).resolve().parent/'quota-stop').exists():break
        certify(i,args.output)
