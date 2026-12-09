"""Exact Gibbs energy counts and shell occupancies for a bijective Hamming-weight code."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb

def histograms(sizes):
    requested=set(sizes)
    a,b=[2],[1,1]
    if 1 in requested:yield 1,b[:]
    for n in range(2,max(requested)+1):
        c=[0]*(n+1)
        for j,count in enumerate(b):
            c[j]+=count;c[j+1]+=count
        for j,count in enumerate(a):
            c[j]+=count;c[j+1]-=count
        assert sum(c)==2**n and all(x>=0 for x in c) and c[-1]==1
        if n in requested:yield n,c[:]
        a,b=b,c

def shell_sums(n,counts):
    """Total target Hamming weight used by each input energy class."""
    shells=[comb(n,k) for k in range(n+1)]
    k=0; remaining=shells[0]; result=[]
    for count in counts:
        total=0
        while count:
            t=min(count,remaining)
            count-=t;remaining-=t;total+=t*k
            if not remaining and k<n:
                k+=1;remaining=shells[k]
        result.append(total)
    assert k==n and not remaining
    return result

class RingCode:
    """Enumerative encoder and inverse, with lexicographic ordering within ties."""
    def __init__(self,n):
        if n<2:
            raise ValueError("the cyclic model below expects at least two sites")
        self.n=n
        self.counts=next(histograms([n]))[1]
        self.hamming=[comb(n,k) for k in range(n+1)]
        # table[length, first bit, preceding bit][remaining energy]
        # includes the final edge back to the first bit.
        self.table={}
        for first in (0,1):
            for prev in (0,1):
                start=[0,0];start[first*prev]=1
                self.table[0,first,prev]=start
        for length in range(1,n):
            for first in (0,1):
                for prev in (0,1):
                    zero=self.table[length-1,first,0]; one=self.table[length-1,first,1]
                    out=[0]*(length+2)
                    for j,c in enumerate(zero):out[j]+=c
                    for j,c in enumerate(one):out[j+prev]+=c
                    self.table[length,first,prev]=out

    @staticmethod
    def _at(a,i):
        return a[i] if 0<=i<len(a) else 0

    @staticmethod
    def _class(counts,r):
        for i,c in enumerate(counts):
            if r<c:return i,r
            r-=c
        raise ValueError("rank outside state space")

    def _bits(self,bits):
        bits=tuple(bits)
        if len(bits)!=self.n or any(b not in (0,1) for b in bits):
            raise ValueError("expected a binary word of the configured length")
        return bits

    def encode(self,word):
        word=self._bits(word);n=self.n
        e=sum(x*word[(i+1)%n] for i,x in enumerate(word))
        r=sum(self.counts[:e]);first=word[0]
        if first:r+=self._at(self.table[n-1,0,0],e)
        for i in range(1,n):
            if word[i]:
                r+=self._at(self.table[n-i-1,first,0],e)
                e-=word[i-1]
        k,r=self._class(self.hamming,r);out=[]
        for i in range(n):
            left=n-i-1;zero=comb(left,k) if 0<=k<=left else 0
            take=int(r>=zero);out.append(take)
            if take:r-=zero;k-=1
        return tuple(out)

    def decode(self,word):
        word=self._bits(word);n=self.n;k=sum(word)
        r=sum(self.hamming[:k])
        for i,b in enumerate(word):
            if b:
                left=n-i-1
                if k<=left:r+=comb(left,k)
                k-=1
        e,r=self._class(self.counts,r)
        zero=self._at(self.table[n-1,0,0],e)
        first=int(r>=zero)
        if first:r-=zero
        out=[first]
        for i in range(1,n):
            zero=self._at(self.table[n-i-1,first,0],e)
            take=int(r>=zero)
            if take:r-=zero;e-=out[-1]
            out.append(take)
        return tuple(out)

def moments(n,counts,r):
    contributions=shell_sums(n,counts)
    u,v=r.numerator,r.denominator
    weights=[u**e*v**(n-e) for e in range(n+1)]
    norm=sum(c*w for c,w in zip(counts,weights))
    en=sum(e*c*w for e,(c,w) in enumerate(zip(counts,weights)))
    target=sum(m*w for m,w in zip(contributions,weights))
    with localcontext() as ctx:
        ctx.prec=55
        z=Decimal(u)/v
        H=Decimal(norm).ln()-n*Decimal(v).ln()-z.ln()*Decimal(en)/norm
        p=Decimal(target)/(n*Decimal(norm))
        cross=-n*(p*p.ln()+(1-p)*(1-p).ln())
        assert cross>H
        return H,cross-H

def enumerate_words(n):
    hist=[0]*(n+1);pairs=[]
    for word in product((0,1),repeat=n):
        e=sum(a*word[(j+1)%n] for j,a in enumerate(word));hist[e]+=1;pairs.append((e,word))
    tally=[0]*(n+1)
    for (e,_),k in zip(sorted(pairs),sorted(sum(word) for _,word in pairs)):
        tally[e]+=k
    return hist,tally

if __name__=="__main__":
    import random
    rng=random.Random(111568)
    for n in [*range(2,12),16,32,64,128,256]:
        codec=RingCode(n)
        values=product((0,1),repeat=n) if n<=11 else (tuple(rng.randrange(2) for _ in range(n)) for _ in range(25))
        for word in values:
            assert codec.decode(codec.encode(word))==word
            assert codec.encode(codec.decode(word))==word
    print("sites,z,source_entropy_nats,upper_bound_on_total_excess_nats")
    sizes=list(range(2,15))+[16,24,32,48,64,96,128,192,256,384,512,768,1024,1536,2048]
    for n,counts in histograms(sizes):
        if n<=14:
            hist,tally=enumerate_words(n)
            assert hist==counts and tally==shell_sums(n,counts)
        for z in (Fraction(1,10),Fraction(1,3),Fraction(1,2),Fraction(4,5),Fraction(9,10)):
            entropy,gap=moments(n,counts,z)
            print(f"{n},{z},{entropy:.12f},{gap:.12f}")
