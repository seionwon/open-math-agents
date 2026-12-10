"""Test a fixed-profile comparison near extremizers, including strong skew."""
import itertools
import json
from pathlib import Path
import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_legendre
from math import cos,sin,pi
rng=np.random.default_rng(12387490)
nodes,gauss=roots_legendre(36)
def quadrature(knots):
    t=np.unique(knots)
    mid=(t[1:]+t[:-1])/2
    half=np.diff(t)/2
    return (mid[:,None]+half[:,None]*nodes).ravel(), (half[:,None]*gauss).ravel()
def knots_side(rate):
    return np.r_[np.array([.03,.15,.4,.85,1.5,3,6,14,35,80])/rate, .03,.15,.4,.8,1.5,3,6,14,35,80]
def profile(x,a):
    d=np.hypot(1,x)
    return np.exp(np.log1p(-a*a)+(a-np.sign(x))*x -1/(d+np.abs(x))+1+np.log1p(d)-np.log(2))
def reference(a):
    x,w=quadrature(np.r_[-knots_side(1+a),0,knots_side(1-a)])
    return (1-a*a)/2*np.dot(w,np.exp(a*x-abs(x))*profile(x,a))
def run(a,hinges,cutoff=None):
    lo=-72/(1+a);hi=72/(1-a)
    if cutoff is not None:lo=max(lo,-cutoff[0]/(1+a));hi=min(hi,cutoff[1]/(1-a))
    knots=np.r_[-knots_side(1+a),0,knots_side(1-a)]
    for (h,e,k) in hinges:
        knots=np.r_[knots,h+np.array([-2,-1,-.1,0,.1,1,2])/(1+abs(e))]
    knots=np.unique(np.r_[lo,hi,knots[(lo<knots)&(knots<hi)]])
    def logdensity(z):
        res=a*z-abs(z)
        for h,e,k in hinges: res-=e*np.maximum(0,k*(z-h))
        return res
    def weighted(knots):
        heights=logdensity(knots)
        top=heights.max()
        xx=[];weights=[]
        for i,(l,r) in enumerate(zip(knots,knots[1:])):
            fl,fr=heights[i:i+2]
            if max(fl,fr)<top-80:continue
            if fl<top-80:l=l+(r-l)*(top-80-fl)/(fr-fl);fl=top-80
            if fr<top-80:r=l+(r-l)*(fl-top+80)/(fl-fr);fr=top-80
            x,w=quadrature(np.linspace(l,r,max(2,int(abs(fr-fl)/3)+2)))
            xx.extend(x);weights.extend(w)
        x=np.array(xx);w=np.array(weights);logf=logdensity(x)
        weight=w*np.exp(logf-logf.max());weight/=weight.sum()
        return x,weight
    x,weight=weighted(knots)
    mu=np.dot(weight,x);z=x-mu;sigma=np.dot(weight,z*z)**.5;skew=np.dot(weight,(z/sigma)**3)
    if abs(skew)>=2-1e-12:return None
    theta=brentq(lambda t:2*(sin(t)**3-cos(t)**3)-skew,0,pi/2,xtol=1e-15)
    u,v=sigma*cos(theta),sigma*sin(theta)
    b=2*u*v/(u+v);alpha=(v-u)/(v+u);m=mu+u-v
    more=m+b*np.r_[-knots_side(1+alpha),0,knots_side(1-alpha)]
    x,weight=weighted(np.unique(np.r_[knots,more[(lo<more)&(more<hi)]]))
    value=np.dot(weight,profile((x-m)/b,alpha))
    ref=reference(alpha)
    return [float(value-ref),float(value),float(ref),float(alpha),float(a),hinges,cutoff]
if __name__=='__main__':
    best=[-1];absolute=[-1,-1];pos=[];unresolved=0
    def save(x):
        global best,absolute,unresolved
        if x is None:
            unresolved+=1
            return
        if x[0]>best[0]:best=x
        if x[1]>absolute[1]:absolute=x
        if x[0]>1e-9:pos.append(x)
    for a,h,e,k in itertools.product([0,.05,.2,.4,.6,.8,.9,.97,.99,.999],[-20,-12,-8,-5,-3,-2,-1,-.5,-.2,.15,.4,1,2,3,5,8,12,20],[.0002,.005,.05,.25,1,5,20],[-1,1]):
        h=h/(1-a*np.sign(h))
        save(run(a,[(float(h),e,k)]))
    for j in range(2500):
        a=float(rng.uniform(-.997,.997))
        h=rng.uniform(-10,10,int(rng.integers(1,6)));h=h/(1-a*np.sign(h))
        hinges=[(float(i),float(10**rng.uniform(-3,1.5)),int(rng.choice([-1,1]))) for i in h]
        cutoff=rng.uniform(4,38,2).tolist() if j%2==0 else None
        save(run(a,hinges,cutoff))
    pos.sort(key=lambda x:x[0],reverse=True)
    print('strong violations',len(pos),'unresolved',unresolved,'best',best,'largest absolute',absolute,flush=True)
    Path('cramer-hinge-stat.json').write_text(json.dumps({'best':best,'absolute':absolute,'top':pos[:15]},indent=2))
