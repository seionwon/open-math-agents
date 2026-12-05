"""Certified BES(3)-bridge area transforms and CDF bounds (Python + python-flint).

A Dirichlet heat-kernel bound controls the entire omitted Airy tail.
Rational Hermite interpolation brackets the CDF by polynomial moments.
"""
from functools import lru_cache
from math import cos, pi
from flint import arb, ctx, fmpq, fmpq_poly

ctx.prec = 360


@lru_cache(maxsize=None)
def eigenvalue(index):
    return -arb.airy_ai_zero(index)


@lru_cache(maxsize=None)
def airy_derivative(index):
    return (-eigenvalue(index)).airy_ai(derivative=1)


def free_kernel(t, x, y):
    """Use a boundary derivative for each endpoint equal to zero."""
    denominator = (2*arb.pi()*t).sqrt()
    if x == 0 and y == 0:
        return 2/(t*denominator)
    if x == 0 or y == 0:
        w = x+y
        return (2*w/t)*(-w*w/(2*t)).exp()/denominator
    return (-(x-y)**2/(2*t)).exp() * (-(-2*x*y/t).expm1())/denominator


def laplace(x, y, s, bits=210):
    """Return a ball containing E[exp(-s A)] for the unit-time bridge."""
    x, y, s = arb(x), arb(y), arb(s)
    if s == 0:
        return arb(1)
    assert x >= 0 and y >= 0 and s > 0
    gamma = (2*s)**(arb(1)/3)
    scale = gamma*gamma/2
    t0 = arb(1)/16
    denominator = free_kernel(arb(1), x, y)
    diagonal = (free_kernel(t0,x,x)*free_kernel(t0,y,y)).sqrt()/denominator
    target = arb(2)**(-bits)
    def tail(index):
        return (-(1-t0)*scale*eigenvalue(index)).exp()*diagonal
    lo, hi = 0, 1
    while not tail(hi+1) < target:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if tail(mid+1) < target:
            hi = mid
        else:
            lo = mid
    def mode(w, index):
        if w == 0:
            return gamma
        return (gamma*w-eigenvalue(index)).airy_ai()/airy_derivative(index)
    total = arb(0)
    for index in range(1, hi+1):
        a = mode(x,index)
        b = a if x == y else mode(y,index)
        total += gamma * (-scale*eigenvalue(index)).exp() * a*b
    return total/denominator + arb(0, tail(hi+1).upper())


def polynomial_bounds(count):
    """Rational lower and upper polynomials for 1[u>=1/2]."""
    assert count >= 3 and count % 2 == 1
    theta = fmpq(1,2)
    left = [fmpq(round(10**7*(1-cos((2*j+1)*pi/(2*count)))/2), 10**7)
            for j in range(count//2)]
    knots = left + [1-x for x in reversed(left)]
    assert all(0 < x < 1 for x in knots) and len(set(knots)) == len(knots)
    u = fmpq_poly([0,1])
    product = fmpq_poly([1])
    for a in knots:
        product *= u-a
    base = fmpq_poly()
    for a in knots:
        if a < theta:
            continue
        ell = (product//(u-a))/product.derivative()(a)
        base += (1-2*(u-a)*ell.derivative()(a))*ell**2
    bump = (product/product(theta))**2
    lower = base-base(theta)*bump
    upper = lower+bump
    assert lower(theta) == 0 and upper(theta) == 1
    for p in [lower,upper]:
        deriv = p.derivative()
        assert all(p(a) == int(a>theta) and deriv(a)==0 for a in knots)
    return lower,upper


def bounds_at_log2(x, y, count=81, h=1):
    """Enclose P(A <= log(2)/h)."""
    ctx.prec = max(ctx.prec, 6*count+160)
    eigenvalue.cache_clear()
    airy_derivative.cache_clear()
    lower, upper = polynomial_bounds(count)
    moments = []
    for a,b in zip(lower,upper,strict=True):
        # Account for cancellation by demanding precision in proportion to the coefficient.
        scale = max(abs(a),abs(b),fmpq(1))
        bits = 64 + int(scale.numerator).bit_length()-int(scale.denominator).bit_length()
        moments.append(laplace(x,y,len(moments)*arb(h),bits))
    return [sum((arb(c)*m for c,m in zip(p,moments,strict=True)),arb(0))
            for p in [lower,upper]]


def outward(value, digits, lower):
    v = value*10**digits
    k = int((v.lower().floor() if lower else v.upper().ceil()).unique_fmpz())
    return f"{k//(10**digits)}.{k%(10**digits):0{digits}d}"


if __name__ == "__main__":
    for x,y in [("0","0"),("0","1"),("0.25","0.75"),("1","2")]:
        val = laplace(x,y,1)
        print(f"x={x}, y={y}, E[exp(-A)] in ({outward(val,12,True)}, {outward(val,12,False)})",flush=True)
    for x,y in [("0","0"),("0","1"),("0.25","0.75")]:
        a,b = bounds_at_log2(x,y)
        print(f"x={x}, y={y}, P(A<=log 2) in ({outward(a,7,True)}, {outward(b,7,False)})",flush=True)
