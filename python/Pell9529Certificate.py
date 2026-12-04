from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import accumulate
from math import factorial, isqrt, prod

d, blocks, digits = 9529, 16, 24
def legendre(p):
    assert all(p % k for k in range(2,isqrt(p)+1))
    squares = {x*x % p for x in range(1,p)}
    return [0] + [1 if i in squares else -1 for i in range(1,p)]
a,b = legendre(13),legendre(733)
assert d == 13*733 and d%4 == 1
chi = [a[n%13]*b[n%733] for n in range(d)]
assert sum(chi)==0
N = blocks*d
Q = 10**digits
fixed = sum(chi[n % d]*(Q//n) for n in range(1,N+1))
period = chi
denominator = 1
correction = F(0)
for k in range(1,11):
    prec = [0]+list(accumulate(period[1:]))
    bias = sum(prec)
    period = [d*x-bias for x in prec]
    denominator *= d
    delta = F(factorial(k-1),prod(range(N+1,N+k+1)))
    correction -= F(period[0],denominator)*delta
    error = F(max(map(abs,period)),denominator)*delta
    if k in (1,2,6,10):
        print("antiderivative",k,"tail error",float(error))
low = F(fixed-N,Q) + correction - error
high = F(fixed+N,Q) + correction + error

def exp_bounds(x,K=96):
    assert 0<x<K+2
    total,term=F(1),F(1)
    for i in range(1,K+1):
        term *= x/i
        total += term
    return total, total+(term*x/(K+1))/(1-x/(K+2))
def check_log(x,lo,hi):
    assert exp_bounds(lo)[1]<x<exp_bounds(hi)[0]
def outward(x,n,up=False):
    scaled=x*10**n
    integer=-((-scaled.numerator)//scaled.denominator) if up else scaled.numerator//scaled.denominator
    return F(integer,10**n)
with localcontext() as ctx:
    ctx.prec=45
    approx=F(Decimal(d).ln())
    l0,l1=outward(approx,22),outward(approx,22,True)
    check_log(d,l0,l1)
    approx=F(Decimal(d).ln().ln())
    ll0,ll1=outward(approx,20),outward(approx,20,True)
    assert exp_bounds(ll0)[1]<l0 and l1<exp_bounds(ll1)[0]
    lower,upper=low/ll1,high/ll0
    def dec(v):
        return Decimal(v.numerator)/Decimal(v.denominator)
    print("L interval",dec(outward(low,17)),dec(outward(high,17,True)))
    print("ratio interval",dec(outward(lower,16)),dec(outward(upper,16,True)))
assert sum((F(1,i) for i in range(1,1025)),F(0))<F(75092,10000)
assert exp_bounds(F(75092,10000))[1]/1024<F(891,500)<lower
x,y=379465748318930788550239559708334138106032,3887307693334796135921404100418383757565
assert x*x-d*y*y==-1
qsmall = 10**10
small = sum(chi[n%d]*(qsmall//n) for n in range(1,4*d+1))
M = max(map(abs,accumulate(chi[1:]+[0])))
assert M==53 and small==39514375634
assert F(small-4*d,qsmall)-F(M,4*d+1)>F(3950,1000)
assert exp_bounds(F(9163,1000))[0]>d and exp_bounds(F(2216,1000))[0]>F(9163,1000)
print("one-pass lower",small,"prefix bound",M,"Pell norm",x*x-d*y*y)
