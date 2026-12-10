"""Sample disjoint winning steps in Weyl's random-flight identity (dimensions 2 and 3)."""
from dataclasses import dataclass
from math import acos, cos, pi, sin, sqrt
from random import Random


@dataclass
class Node:
    radius: float
    label: int = -1
    left: object = None
    right: object = None


def radial_sum(a,b,t):
    """t is the cosine of the angle measured from opposition."""
    return sqrt(max(0.0,(a-b)**2+2*a*b*(1-t)))


def subtree(labels,lengths,dim,rng):
    if len(labels)==1:
        i=labels[0]
        return Node(lengths[i],i)
    half=len(labels)//2
    left=subtree(labels[:half],lengths,dim,rng)
    right=subtree(labels[half:],lengths,dim,rng)
    t=cos(pi*rng.random()) if dim==2 else 2*rng.random()-1
    return Node(radial_sum(left.radius,right.radius,t),-1,left,right)


def cap(a,b,s,dim):
    """Probability that an independent sum of lengths b and s falls inside a."""
    if b==0 or s==0:
        return float(a>max(b,s))+0.5*(a==max(b,s))
    if a<=abs(b-s):return 0.0
    if a>=b+s:return 1.0
    lim=(b*b+s*s-a*a)/(2*b*s)
    lim=max(-1.0,min(1.0,lim))
    return acos(lim)/pi if dim==2 else (1-lim)/2


def inside(a,b,s,w,dim,rng):
    """New outside radius, given that it is inside the chosen child's radius a."""
    if b==0 or s==0:return max(b,s)
    if w<=0:raise ArithmeticError('an empty cap was selected')
    t=cos(pi*w*rng.random()) if dim==2 else 1-2*w*rng.random()
    return radial_sum(b,s,t)


def draw(lengths,rng,dim=2):
    if dim not in (2,3) or not lengths or min(lengths)<=0:
        raise ValueError('use positive lengths in dimension 2 or 3')
    if len(lengths)==1:return 0
    labels=list(range(len(lengths)))
    while True:
        # A fixed singleton at the 3D root bounds the root weighting.
        cut=len(labels)//2 if dim==2 else 1
        l=subtree(labels[:cut],lengths,dim,rng)
        r=subtree(labels[cut:],lengths,dim,rng)
        top=max(l.radius,r.radius)
        if dim==2 or rng.random()*top<=lengths[0]:break
    if l.radius==r.radius:
        take_left=rng.randrange(2)==0
    else:take_left=l.radius>r.radius
    node,out=(l,r.radius) if take_left else (r,l.radius)
    while node.label<0:
        l,r=node.left,node.right
        a,b=l.radius,r.radius
        wa,wb=cap(a,b,out,dim),cap(b,a,out,dim)
        ma,mb=a**(2-dim)*wa,b**(2-dim)*wb
        if ma+mb<=0:raise ArithmeticError('the chosen parent has zero conditional mass')
        if rng.random()*(ma+mb)<ma:
            out=inside(a,b,out,wa,dim,rng)
            node=l
        else:
            out=inside(b,a,out,wb,dim,rng)
            node=r
    return node.label


def direction(dim,rng):
    a=2*pi*rng.random()
    if dim==2:return cos(a),sin(a)
    z=2*rng.random()-1
    r=sqrt(1-z*z)
    return r*cos(a),r*sin(a),z


def verify(lengths,dim,count,seed):
    # Independent original directions supply direct dominance probabilities.
    first=Random(seed);second=Random(seed+1)
    n=len(lengths);wins=[0]*n;weights=[0.0]*n;normal=0.0
    for _ in range(count):
        wins[draw(lengths,first,dim)]+=1
        v=[tuple(a*c for c in direction(dim,second)) for a in lengths]
        s=tuple(map(sum,zip(*v)))
        rad=sqrt(sum(u*u for u in s))
        normal+=rad**(2-dim)
        for i,(a,z) in enumerate(zip(lengths,v)):
            if sum((x-y)**2 for x,y in zip(s,z))<a*a:weights[i]+=a**(2-dim)
    estimates=[z/normal for z in weights]
    empirical=[z/count for z in wins]
    error=max(abs(a-b) for a,b in zip(estimates,empirical))
    assert abs(sum(estimates)-1)<0.022 and error<0.017
    print(dim,tuple(lengths),count,'direct weights',[round(x,5) for x in estimates],
          'tree',[round(x,5) for x in empirical],flush=True)


if __name__=='__main__':
    for d in (2,3):
        for i,lengths in enumerate(((1,1,1),(1,1.3,1.7,2.2),(0.3,0.8,1.1,1.4,1.7,2.0))):
            verify(lengths,d,70000,100*d+10*i)
