"""Verify the two leading formulae against the exact rational partition waves."""
from fractions import Fraction
from math import comb,factorial,lcm
import sys
from sun_cyclotomic import groups

def top_degrees(i,parity):
    out=groups(i,parity)
    A=Fraction(1,factorial(i)*factorial(i-1))
    S=Fraction(comb(2*i+2,i+1),i*(i+1)*(i+2))
    T=Fraction(i*(i-1),2*(2*i+1))*S
    s=(-1)**parity
    for j in (i,i-1,i-2):
        values={}
        const=0
        for h,row in out.items():
            v=[p[j] for p in row]
            if len(set(v))==1:const+=v[0]
            else:values[h]=v
        period=lcm(3,*values)
        for r in range(period):
            m=2*r+parity
            w3=2 if m%3==0 else -1
            C=T+i*(i-1)*(s*Fraction(i*i-i-8,8)+Fraction(w3,3))
            expect={i:0,i-1:s*2**(i-1)*A,i-2:2**(i-2)*A*(s*parity*(i-1)+C)}[j]
            x=const+sum(v[r%h] for h,v in values.items())
            assert int(x.numerator)*expect.denominator==expect.numerator*int(x.denominator),(i,parity,j,r,expect,x)
    return len(out)

if __name__=='__main__':
    for i in range(int(sys.argv[1]),int(sys.argv[2])+1):
        for p in (0,1):top_degrees(i,p)
        print(i,'both parities, all residues',flush=True)
