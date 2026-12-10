"""Dyadic certificates for prime gaps from expectations of finite, uniform coprime-sample minima."""
import argparse
import csv
from functools import lru_cache
from math import gcd,isqrt,prod
import sys

def ceildiv(a,b):
    return -((-a)//b)

def power_interval(a,b,m,scale):
    """Outward-rounded lower and upper numerators for (a/b)^m."""
    if not (0<=a<=b and b>0 and m>=0 and scale>0):
        raise ValueError("invalid probability, precision, or sample count")
    if a==0:
        return (0,0) if m else (scale,scale)
    if a==b or not m:
        return scale,scale
    lo,hi = a*scale//b,ceildiv(a*scale,b)
    left,right = scale,scale
    while m:
        if m&1:
            left = left*lo//scale
            right = ceildiv(right*hi,scale)
        m //= 2
        if m:
            lo = lo*lo//scale
            hi = ceildiv(hi*hi,scale)
    return left,right

def mean_interval(modulus,card,samples,scale):
    """Sum exact survival probabilities until the remaining tail has a certified small mass."""
    if modulus<=2 or card<1 or samples<1:
        raise ValueError("an actual nonempty sampling population is required")
    @lru_cache(maxsize=None)
    def weight(count):
        return power_interval(card-count,card,samples,scale)
    selected=lo=hi=0
    for t in range(modulus):
        if t>1 and gcd(t,modulus)==1:
            selected+=1
        lower,upper=weight(selected)
        # All later survival probabilities are at most the current one.
        remainder=(modulus-t)*upper
        if remainder*2**48<=scale:
            return lo,hi+remainder,t
        lo+=lower
        hi+=upper
    return lo,hi,modulus

def certify(N,cardN,M,cardM):
    m=max(cardN,cardM)*(max(N,M).bit_length()+8)
    bits=max(N,M).bit_length()+m.bit_length()+80
    scale=1<<bits
    nlo,nhi,cutN=mean_interval(N,cardN,m,scale)
    mlo,mhi,cutM=mean_interval(M,cardM,m,scale)
    errorN=N*power_interval(cardN-1,cardN,m,scale)[1]
    errorM=M*power_interval(cardM-1,cardM,m,scale)[1]
    lower=mlo-nhi-errorM
    upper=mhi-nlo+errorN
    lo_int,hi_int=ceildiv(lower,scale),upper//scale
    # Outward-rounded endpoints with a common, compact denominator for the CSV.
    return (m.bit_length(),cutN,cutM,lower*(1<<48)//scale,
            ceildiv(upper*(1<<48),scale),lo_int,hi_int)

def primes_up_to(stop):
    flags=bytearray([1])*(stop+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(stop)+1):
        if flags[p]:
            flags[p*p:stop+1:p]=bytes((stop-p*p)//p+1)
    return [i for i in range(2,stop+1) if flags[i]]

def records(levels):
    limit=16
    while len(primes:=primes_up_to(limit))<levels+4:
        limit*=2
    N=2; phi=1
    for i in range(1,levels+1):
        p,q,r=primes[i:i+3]
        N*=p;phi*=p-1
        M=N*q;phiM=phi*(q-1)
        row=certify(N,phi-1,M,phiM-1)
        if row[-2:]!=(r-q,r-q):
            raise ArithmeticError(f'interval failed the independent sieve check for {p},{q}')
        yield (p,q,*row)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--levels',type=int,default=40)
    args=parser.parse_args()
    if args.levels<1:parser.error('levels must be positive')
    wr=csv.writer(sys.stdout,lineterminator='\n')
    wr.writerow(('p','q','sample_count_bits','cutoff_p','cutoff_q','lower_times_2pow48_floor',
                 'upper_times_2pow48_ceiling','least_possible_integer','greatest_possible_integer'))
    wr.writerows(records(args.levels))
