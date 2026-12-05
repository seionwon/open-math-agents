"""Size-biased spectral density at finite and infinite depth (python-flint)."""
from fractions import Fraction as Q
from math import comb, factorial
from flint import arb, ctx, fmpq


def real(q):
    q = Q(q)
    return arb(fmpq(q.numerator,q.denominator))


def location(q, depth=None):
    angle = arb.pi()*q
    if depth is None:
        return angle.sin()/angle * (angle*angle.cos()/angle.sin()-1).exp()
    h = 1/arb(depth+1)
    return (h*angle/(h*angle).sin())*(angle.sin()/angle)*(
        depth*((1-h).log() + (angle.sin()/((1-h)*angle).sin()).log())).exp()


def inverse_angle(x, depth=None, bits=120):
    if not 0 < x < 1:
        raise ValueError("require 0 < x < 1")
    lo, hi = Q(0), Q(1)
    for _ in range(bits):
        mid=(lo+hi)/2
        y=location(real(mid),depth)
        if y > real(x):
            lo=mid
        elif y < real(x):
            hi=mid
        else:
            raise ArithmeticError("increase precision for the inverse test")
    return real(lo).union(real(hi))


def size_density(x, depth=None):
    q = inverse_angle(x,depth)
    if depth is None:
        return arb(1).exp()*q
    h=1/arb(depth+1)
    angle=arb.pi()*q
    edge=arb(depth+1)*(1+1/arb(depth))**depth
    return edge/arb.pi()*(h*angle).sin()*angle.sin()/((1-h)*angle).sin()


def corrected_density(x, depth):
    q = inverse_angle(x)
    theta = arb.pi()*q
    return arb(1).exp()*q*(1+theta*theta.cos()/theta.sin()/(depth+1))


def finite_moment(n,k):
    edge=Q((n+1)**(n+1),n**n)
    fc=Q(comb((n+1)*(k+1),k+1),n*(k+1)+1)
    return fc/edge**k


if __name__ == "__main__":
    ctx.prec = 280
    print("x  limit  depth100  corrected100  error100  error200")
    for x in [Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(9,10)]:
        f, f100, approx = size_density(x),size_density(x,100),corrected_density(x,100)
        print(x, *(z.str(12) for z in (f,f100,approx,f100-approx,size_density(x,200)-corrected_density(x,200))))
    print("k  400*(finite moment / limiting moment - 1)  first correction")
    for k in range(1,5):
        limit=arb((k+1)**k)/(arb(factorial(k+1))*arb(k).exp())
        rel=400*(real(finite_moment(400,k))/limit-1)
        print(k,rel.str(12),Q(k,k+1))
