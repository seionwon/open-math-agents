"""Gaussian CDFs of the multi-mode scattering ratio by quartic slicing."""
import math
import cmath
import numpy as np
from numpy.polynomial import polynomial as pol
from scipy.special import ndtr, erf, erfc
from scipy.integrate import quad


def pair_score(x,y,k):
    w=cmath.exp(1j*k)
    return 4*(x*x+.25)*(y*y+.25)/abs((y-.5j)+w*(x-.5j))**4


def direct(values,k):
    z=np.array([cmath.exp(1j*(i+1)*k)/(v-.5j) for i,v in enumerate(values)])
    return abs(sum(a*b for i,a in enumerate(z) for j,b in enumerate(z) if i!=j)/sum(z)**2)**2


def gaussian_band(a,b):
    if a>=0:return ndtr(-a)-ndtr(-b)
    return ndtr(b)-ndtr(a)


def pencil(prefix,k,s):
    z=np.array([cmath.exp(1j*(i+1)*k)/(v-.5j) for i,v in enumerate(prefix)])
    a=sum(z);b=sum(z*z);c=cmath.exp(1j*(len(prefix)+1)*k)
    d=a*a-b;e=2*a*c;h=a*(-.5j)+c
    u=np.array([-.25*d-.5j*e,-1j*d+e,d])
    den=np.array([h*h,2*a*h,a*a])
    return pol.polysub(pol.polymul(u,np.conj(u)),s*pol.polymul(den,np.conj(den))).real


def section_coeff(coeff,positive=False):
    coeff=np.trim_zeros(coeff,'b')
    if not len(coeff):return 0.0 if positive else 1.0
    coeff=coeff/np.max(np.abs(coeff))
    roots=pol.polyroots(coeff)
    rr=sorted(r.real for r in roots if abs(r.imag)<2e-7*(1+abs(r.real)))
    bounds=[-math.inf]+rr+[math.inf]
    ans=0.0
    for a,b in zip(bounds,bounds[1:]):
        if a==b:continue
        t=(0.0 if math.isinf(b) else b-1-abs(b)*.125) if math.isinf(a) else (
            a+1+abs(a)*.125 if math.isinf(b) else (a+b)/2)
        if (pol.polyval(t,coeff)>0)==positive:ans+=gaussian_band(a,b)
    return ans


def section(prefix,k,s,positive=False):
    if len(prefix)==0:return float(0>s) if positive else float(0<=s)
    return section_coeff(pencil(prefix,k,s),positive)


def normal(x):return math.exp(-x*x/2)/math.sqrt(2*math.pi)


def special_tail(s,opposite):
    if s<=.25:raise ValueError('the tail formula here uses s>1/4')
    if opposite:
        def prob(u):
            d=1-2*u*u;h=u*u+.5
            # Positive root of (4s-1)y² - d*y - h² =0, stably rationalized.
            sq=math.hypot(d,2*math.sqrt(4*s-1)*h)
            y=2*h*h/(sq-d) if d<0 else (d+sq)/(2*(4*s-1))
            return erf(math.sqrt(y/2))
    else:
        def prob(u):
            y=u*u-.5+math.sqrt(s*(1+2*u*u)**2-2*u*u)
            return erfc(math.sqrt(y/2))
    return 2*quad(lambda u:normal(u)*prob(u),0,10,epsabs=1e-280,epsrel=2e-10,limit=160)[0]


def regular_tail(s,k):
    # In D=(y-y0)+w(x-x0) coordinates the exceptional pole is at zero.
    # Integrate after setting D=s^(-1/4) r exp(i theta). The first radial
    # change of sign bounds the pole neighborhood throughout the audit range.
    w=cmath.exp(1j*k);x0=.5/math.tan(k/2);y0=-x0;scale=s**(-.25)
    def radial(theta):
        dx=math.sin(theta)/w.imag;dy=math.cos(theta)-w.real*dx
        p=pol.polymul([x0*x0+.25,2*x0*dx*scale,dx*dx*scale**2],
                      [y0*y0+.25,2*y0*dy*scale,dy*dy*scale**2])*4
        p=np.pad(p,(0,5-len(p)));p[4]-=1
        assert p[4]<0
        roots=sorted(float(v.real) for v in pol.polyroots(p)
                     if abs(v.imag)<1e-8 and v.real>0)
        bounds=[0.0]+roots
        result=0.0
        for a,b in zip(bounds,bounds[1:]):
            if pol.polyval((a+b)/2,p)>0:
                result+=quad(lambda r:r*normal(x0+scale*dx*r)*normal(y0+scale*dy*r),
                             a,b,epsabs=1e-14)[0]
        return result
    return scale**2*quad(radial,0,2*math.pi,epsabs=2e-10)[0]/abs(w.imag)


def audit():
    rng=np.random.default_rng(469101)
    for n in range(1,10):
        for _ in range(100):
            prefix=rng.normal(size=n);t=float(rng.normal());k=float(rng.uniform(-3,3))
            s=float(rng.uniform(.05,3))
            v=direct([*prefix,t],k)
            assert (v<=s)==(pol.polyval(t,pencil(prefix,k,s))<=0)
    print('900 original double sums vs quartic sublevel tests (2 to 10 modes).',flush=True)
    for n in (2,3,5):
        k=1.3;s=.6
        # Conditional probability computed for each Gaussian prefix and compared
        # with independent last-coordinate samples, using the original double sum.
        errors=[]
        for _ in range(6000):
            x=rng.normal(size=n-1)
            errors.append(float(direct([*x,rng.normal()],k)<=s)-section(x,k,s))
        dif=float(np.mean(errors));se=float(np.std(errors,ddof=1)/math.sqrt(len(errors)))
        assert abs(dif)<5*se
        print('conditional CDF audit N, discrepancy, standard error',n,round(dif,6),round(se,6))
    for k in (.9,1.7,2.6):
        x=.5/math.tan(k/2);expected=(x*x+.25)*math.exp(-x*x)/abs(math.sin(k))
        for s in (1e4,1e8,1e12):
            observed=regular_tail(s,k)*math.sqrt(s)
            print('ordinary phase k,s,scaled tail / leading constant',k,s,format(observed/expected,'.10g'))
            if s==1e12:assert abs(observed/expected-1)<4e-5
    opposite=math.sqrt(2/math.pi)*2*quad(lambda u:normal(u)*math.sqrt(u*u/2+.25),0,12)[0]
    for s in (1e4,1e8,1e12):
        ratio=s**.25*special_tail(s,True)/opposite
        print('opposite phase s, observed/predicted',s,format(ratio,'.12g'))
        if s==1e12:assert abs(ratio-1)<1e-5
    for s in (1e2,1e4,1e6):
        lead=math.exp(.25-math.sqrt(s)/2)/math.sqrt(math.pi*s)
        ratio=special_tail(s,False)/lead
        print('aligned phase s, observed/predicted',s,format(ratio,'.12g'))
        if s==1e6:assert abs(ratio-1)<.01


if __name__=='__main__':audit()
