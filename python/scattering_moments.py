"""Finite Gaussian resolvent moments and a quadrature-free scattering CDF expansion."""
from functools import cache
from itertools import product
from math import comb, factorial
import mpmath as mp


def compositions(n,parts):
    if parts==1:
        yield (n,)
        return
    for j in range(n+1):
        for others in compositions(n-j,parts-1):yield (j,*others)


def multinomial(counts):
    total=factorial(sum(counts))
    for c in counts:total//=factorial(c)
    return total


def moment_engine(n,angle,s):
    if n<1:raise ValueError('at least one mode is required')
    w=mp.exp(mp.j*angle)
    @cache
    def pure(a):
        if a==0:return mp.mpf(1)
        if a==1:return mp.j*mp.sqrt(mp.pi/2)*mp.exp(mp.mpf(1)/8)*mp.erfc(1/(2*mp.sqrt(2)))
        return -(pure(a-2)+mp.j*pure(a-1)/2)/(a-1)

    @cache
    def mixed(a,b):
        if not b:return pure(a)
        if not a:return pure(b).conjugate()
        return (mixed(a,b-1)-mixed(a-1,b))/mp.j

    @cache
    def many(count,p,q,r,t):
        if count==0:return int(p+q+r+t==0)
        if count==1:
            return w**(p-q+2*(r-t))*mixed(p+2*r,q+2*t)
        ans=0
        for i,j,h,l in product(range(p+1),range(q+1),range(r+1),range(t+1)):
            coefficient=comb(p,i)*comb(q,j)*comb(r,h)*comb(t,l)
            exponent=count*(i-j+2*(h-l))
            ans+=coefficient*phase(exponent)*mixed(i+2*h,j+2*l)*many(count-1,p-i,q-j,r-h,t-l)
        return ans

    @cache
    def phase(exponent):
        return w**exponent

    @cache
    def raw(m):
        ans=0
        for a,b,c,d in compositions(m,4):
            factor=multinomial((a,b,c,d))*(1-s)**a*(-1)**(b+c)
            if factor:
                ans+=factor*many(n,2*(a+b),2*(a+c),c+d,b+d)
        # The imaginary part is identically zero in exact arithmetic.
        if abs(mp.im(ans))>mp.eps**mp.mpf('.55')*max(1,abs(ans)):
            raise ArithmeticError('increase the decimal working precision')
        return mp.re(ans)
    return pure,mixed,raw


def approximation(n,angle,s,iteration):
    """Integral of the proved indicator polynomial. Small iterations are practical."""
    if iteration<0:raise ValueError('iteration must be nonnegative')
    _,_,raw=moment_engine(n,angle,s)
    poly=[0,1]
    def multiply(a,b):
        v=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]+=x*y
        return v
    for _ in range(iteration):
        cube=multiply(multiply(poly,poly),poly)
        poly=[(3*(poly[i] if i<len(poly) else 0)-x)*mp.mpf('.5') for i,x in enumerate(cube)]
    out=[mp.mpf(0)]*max(len(poly),2*iteration+3)
    out[0]=1
    for i,c in enumerate(poly):out[i]-=c
    for j in range(iteration+2):out[2*j]+=(-1)**j*comb(iteration+1,j)
    bound=64*n**4*(1+abs(s))
    return sum(c*raw(i)/bound**i for i,c in enumerate(out) if c)/2


def audit():
    import numpy as np
    mp.mp.dps=55
    # For independent verification, x=tan(t/2)/2 maps the bounded resolvent
    # to sin(t)+i(1+cos(t)). Periodic quadrature is used only for this audit.
    t=np.linspace(-np.pi,np.pi,320,endpoint=False)+np.pi/320
    x=np.tan(t/2)/2
    weights=np.exp(-x*x/2)/(4*np.cos(t/2)**2*np.sqrt(2*np.pi))*(2*np.pi/len(t))
    u=np.sin(t)+1j*(1+np.cos(t))
    assert abs(weights.sum()-1)<2e-14
    _,h,_=moment_engine(2,mp.mpf('1.7'),mp.mpf('.6'))
    for a,b in product(range(7),repeat=2):
        reference=np.dot(weights,u**a*u.conj()**b)
        assert abs(complex(h(a,b))-reference)<2e-12*max(1,abs(reference))
    print('49 one-coordinate mixed moments agree with independent quadrature.')
    for angle,s in [('1.3','.6'),('0','1.2'),(str(mp.pi),'.4')]:
        w=np.exp(1j*float(angle))
        z=w*u[:,None];v=w*w*u[None,:]
        joint=weights[:,None]*weights[None,:]
        for n in (1,2):
            _,_,moment=moment_engine(n,mp.mpf(angle),mp.mpf(s))
            Y=abs((z+v)**2-z**2-v**2)**2-float(s)*abs(z+v)**4 if n==2 else -float(s)*abs(z)**4
            weight=joint if n==2 else weights[:,None]
            for m in range(5):
                reference=float(np.sum(weight*Y**m))
                got=float(moment(m))
                assert abs(got-reference)<3e-11*max(1,abs(reference)),(n,m,got,reference)
        print('one and two modes, raw moments 0..4 agree; angle, threshold',angle[:10],s)
    for n in (1,2):
        v=approximation(n,mp.mpf('1.3'),mp.mpf('.6'),1)
        print('iteration one CDF-polynomial expectation, n=',n,mp.nstr(v,15))
    assert approximation(1,mp.mpf('2'),mp.mpf('0'),1)==1


if __name__=='__main__':audit()
