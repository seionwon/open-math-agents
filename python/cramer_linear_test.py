"""Test a three-moment asymmetric Laplace comparator for piecewise-affine log densities."""
import json
import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_laguerre, roots_legendre
from math import pi,sin,cos,sqrt,e
from pathlib import Path
rng=np.random.default_rng(387490)
xg,wg=roots_legendre(28)
xw,ww=roots_laguerre(90)

def moment_comparator(x, weights):
    mu=np.dot(x,weights)
    xc=x-mu
    sigma=sqrt(np.dot(xc**2,weights))
    skew=np.dot(xc**3,weights)/sigma**3
    theta=brentq(lambda z: 2*(sin(z)**3-cos(z)**3)-skew,0,pi/2)
    u,v=sigma*cos(theta),sigma*sin(theta)
    b=2*u*v/(u+v);a=(v-u)/(v+u); mode=mu+u-v
    z=(x-mode)/b
    s=np.hypot(1,z)
    logphi=np.log1p(-a*a)+(a-np.sign(z))*z-1/(s+np.abs(z))+1+np.log1p(s)-np.log(2)
    determined=np.dot(weights,np.exp(logphi))
    def half(s):
        rate=1-s
        W=1+xw/rate
        poly=W+2+2/W+2/W**2+1/W**3
        return np.dot(ww,poly*np.exp(-rate-s/W)/rate)
    ref=(1-a*a)**2*e*(half(a)+half(-a))/16
    return determined-ref,determined,ref,mu,sigma,skew,a

def check(example):
    knots,h=map(np.array,example)
    length=np.diff(knots); mid=(knots[1:]+knots[:-1])/2
    x=(mid[:,None]+length[:,None]*xg[None,:]/2).flatten()
    z=(h[1:]+h[:-1])[:,None]/2+(h[1:]-h[:-1])[:,None]*xg[None,:]/2
    weights=(np.exp(z-z.max())*wg[None,:]*length[:,None]/2).flatten()
    return moment_comparator(x,weights/weights.sum())

if __name__=='__main__':
    best=(-10,None);largest=(-10,None)
    for i in range(12000):
        m=int(rng.integers(1,8));knots=np.r_[0,np.cumsum(rng.uniform(.15,1.9,m))]
        slopes=np.sort(rng.uniform(-7,7,m))[::-1]
        h=np.r_[0,np.cumsum(slopes*np.diff(knots))]
        eg=[knots.tolist(),h.tolist()]
        value=check(eg)
        if value[0]>best[0]:best=(value[0],(eg,value))
        if value[1]>largest[0]:largest=(value[1],(eg,value))
    print('largest reference excess',float(best[0]),'largest absolute test',float(largest[0]))
    Path('cramer-linear-examples.json').write_text(json.dumps({'excess':best[1],'absolute':largest[1]},indent=2))
