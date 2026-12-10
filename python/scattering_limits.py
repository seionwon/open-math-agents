"""Phase-dependent large-N laws, and optimal cost of a large aligned fluctuation."""
from math import pi,sqrt
import numpy as np
from scipy.special import erfcx
import mpmath as mp
from scattering_moments import moment_engine


def constants():
    mp.mp.dps=50
    j,h,_=moment_engine(1,mp.mpf(0),mp.mpf(0))
    mu=complex(j(1));nu=complex(j(2))
    v=(complex(h(1,1))-abs(mu)**2).real
    b=(complex(h(2,2))-abs(nu)**2).real
    return mu,nu,v,b,complex(j(2))-mu**2,complex(j(3))-mu*nu,complex(j(4))-nu**2


def limiting_simulation(kind,draws,rng,drift=0):
    mu,nu,v,b,k1,k12,k2=constants()
    e=rng.exponential(size=draws);a=rng.normal(size=draws);theta=rng.uniform(0,2*pi,draws)
    if kind=='ordinary':return sqrt(2*b)/v*a/e
    if kind=='cube':
        rem=b-abs(k12)**2/v
        return -2*np.real(k12*np.exp(-3j*theta))/(v*np.sqrt(v*e))+sqrt(2*rem)/v*a/e
    if kind=='quarter':return np.sqrt(2*(b+np.real(k2*np.exp(-4j*theta))))/v*a/e
    if kind=='opposite':
        z=sqrt((v+k1.real)/2)*a+1j*sqrt((v-k1.real)/2)*rng.normal(size=draws)
        return abs(1-nu/z**2)**2
    if kind=='near_zero':
        z=np.sqrt(v*e)*np.exp(1j*theta)+drift*mu
        f=sqrt(b/2)*(a+1j*rng.normal(size=draws))+drift*nu
        return -2*np.real(f/z**2)
    if kind=='aligned':
        # Variance of the real part of B / mu^2 - 2 nu A / mu^3.
        mp.mp.dps=45
        _,h,_=moment_engine(1,mp.mpf(0),mp.mpf(0))
        co=[0,-2*nu/mu**3,1/mu**2]
        center=sum(co[i]*complex(h(i,0)) for i in (1,2))
        second=sum(co[i]*co[j]*complex(h(i+j,0)) for i in (1,2) for j in (1,2))-center**2
        norm=sum(co[i]*co[j].conjugate()*complex(h(i,j)) for i in (1,2) for j in (1,2))-abs(center)**2
        return sqrt(2*(norm+second).real)*a
    raise ValueError(kind)


def finite(n,k,kind,number,rng):
    j=np.arange(1,n+1);ph=np.exp(1j*k*j)
    mu,nu,*_=constants()
    values=[]
    for start in range(0,number,64):
        x=rng.normal(size=(min(64,number-start),n))
        z=ph/(x-.5j)
        g=z.sum(axis=1);f=(z*z).sum(axis=1)
        d=f/g**2
        scaled=abs(d)**2-2*d.real
        if kind=='opposite':v=1+scaled
        elif kind=='aligned':v=sqrt(n)*(n*scaled+2*(nu/mu**2).real)
        else:v=sqrt(n)*scaled
        values.extend(v)
    return np.array(values)


def audit():
    rng=np.random.default_rng(469103)
    mu,nu,v,b,*_=constants()
    print('mu,nu,v1,v2',mu,nu,v,b,flush=True)
    scale=sqrt(2*b)/v
    sim=limiting_simulation('ordinary',500000,rng)
    err=max(abs(float(np.mean(abs(sim)>x))-(1-erfcx(scale/(sqrt(2)*x)))) for x in (.2,.5,1.,3.,10.,25.))
    assert err<.003
    print('universal absolute-tail erfcx formula, largest MC discrepancy',format(err,'.6f'),flush=True)
    for kind,k in [('ordinary',1.2),('cube',2*pi/3),('quarter',pi/2),('opposite',pi),('aligned',0),('near_zero',0)]:
        reference=limiting_simulation(kind,180000,rng,drift=.7)
        cuts=np.quantile(reference,[.1,.25,.5,.75,.9])
        for n in (288,2304):
            angle=(2*pi+2*pi*.7/sqrt(n))/n if kind=='near_zero' else k
            sample=finite(n,angle,kind,6000,rng)
            gaps=[abs(np.mean(sample<=x)-np.mean(reference<=x)) for x in cuts]
            print(kind,'N',n,'maximum CDF gap at five interior quantiles',format(max(gaps),'.5f'),flush=True)
            if n==2304:assert max(gaps)<.075,(kind,gaps)
    for n in range(2,15):
        p=n//2;q=n-p
        cost=n*(p**3+q**3)/(8*p*q)
        formula=n*n/8 if n%2==0 else n*n*(n*n+3)/(8*(n*n-1))
        assert abs(formula-cost)<1e-12
        assert cost==min(n*(h**3+(n-h)**3)/(8*h*(n-h)) for h in range(1,n))
        t=1000
        total=2*sqrt(p*q/n)
        # Shrink inverse coordinates slightly to enter the strict tail.
        y=np.array([p/total]*p+[-q/total]*q)*1.001
        u=1/(t*y-.5j);g=sum(u);f=sum(u*u)
        assert abs(1-f/g**2)**2>t**4
    print('optimal aligned sign splits and near-minimum event witnesses verified for N=2..14.')


if __name__=='__main__':audit()
