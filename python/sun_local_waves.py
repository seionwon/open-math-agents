"""Restricted partition waves by local polynomial congruences at each cyclotomic factor."""
from functools import cache
from flint import fmpq_poly as P, fmpz_poly as Z, fmpq_series as Series, ctx

X=P([0,1]);Zx=Z([0,1]);one=Z([1])
@cache
def cyclo(d):return Z.cyclotomic(d)
@cache
def linear_powers(j):return (1-Zx)**j
@cache
def binomial_rows(e):
    base=P([1])
    for j in range(1,e):base=base*(X+j)/j
    return tuple(base(X-j) for j in range(e))

def ordinary_pole(k,sign):
    e=k if sign==1 else k//2
    if not e:return P([])
    ctx.cap=max(ctx.cap,e+1)
    denominator=one
    for j in range(1,k+1):
        term=1-sign**j*linear_powers(j)
        if sign**j==1:
            assert term[0]==0
            term=term.right_shift(1)
        denominator=denominator.mul_low(term,e)
    numerator=(sign**k*linear_powers(k)).truncate(e)
    local=Series(P(numerator),prec=e)/Series(P(denominator),prec=e)
    polynomial=P(list(local))
    assert polynomial.mul_low(P(denominator),e)==P(numerator)
    choose=P([1]);out=P([])
    for j in range(e):
        out+=polynomial[e-j-1]*choose
        choose=choose*(X+j+1)/(j+1)
    return out

class Factory:
    def __init__(self):
        self.prefix={}
    def family(self,k):
        if k==1:return {1:[P([1])]}
        smooth=ordinary_pole(k,1);alt=ordinary_pole(k,-1)
        waves={1:[smooth],2:[alt,-alt]}
        numerator_x=Zx**k
        for d in range(3,k+1):
            e=k//d
            phi=cyclo(d);modulus=phi**e
            prev=self.prefix.get(d)
            if prev and prev[0]==k-1 and prev[1]==e:
                product=prev[2]*(1-numerator_x)%modulus
            else:
                product=one
                for j in range(1,k+1):
                    factor=1-Zx**j
                    if j%d==0:
                        factor,remainder=divmod(factor,phi)
                        assert not remainder
                    product=product*factor%modulus
            self.prefix[d]=(k,e,product)
            q=P(modulus);b=P(product);num=P(numerator_x%modulus)
            g,inv,_=b.xgcd(q);assert g==1
            piece=num*inv%q
            assert (piece*b-num)%q==0
            lift,r=divmod(1-Zx**d,phi);assert not r
            coef=piece*P(lift**e)
            assert coef.degree()<e*d
            basis=binomial_rows(e)
            row=[]
            for r in range(d):
                wave=sum((coef[r+d*j]*v for j,v in enumerate(basis) if coef[r+d*j]),P([]))
                row.append(wave((X-r)/d))
            waves[d]=row
        return waves

if __name__=='__main__':
    import sys
    from time import monotonic
    from sun_cyclotomic import family
    fact=Factory()
    for k in range(1,int(sys.argv[1])+1):
        t=monotonic();waves=fact.family(k);runtime=monotonic()-t
        if k<=int(sys.argv[2]):
            assert waves==family(k)
            family.cache_clear()
        if k%5==0:print(k,round(runtime,3),flush=True)
