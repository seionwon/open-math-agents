"""Certified enclosure of the Laplace constant and independent checks on its exponential tilts.

The certificate uses only the Python standard library. Use --check for optional SciPy quadrature.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, factorial


def laplace_enclosure(order=85):
    # L_n(t) = sum_j (-1)^j binom(n,j) t^j/j!. The proof works with any
    # polynomial nonzero at -1; Laguerre gives a fast exact remainder bound.
    if order < 1:
        raise ValueError('Require a positive polynomial degree')
    polynomial = [Fraction((-1)**j*comb(order,j),factorial(j)) for j in range(order+1)]
    at_minus_one = sum(c*(-1)**j for j,c in enumerate(polynomial))
    square = [Fraction(0)]*(2*order+1)
    for i,x in enumerate(polynomial):
        for j,y in enumerate(polynomial):
            square[i+j] += x*y
    norm = sum(c*factorial(j) for j,c in enumerate(square))
    assert norm == 1
    numerator = [-c/at_minus_one**2 for c in square]
    numerator[0] += 1
    quotient = [Fraction(0)]*(len(numerator)-1)
    for i in reversed(range(len(quotient))):
        quotient[i] = numerator[i+1]
        numerator[i] -= quotient[i]
    assert numerator[0] == 0
    lower = sum(c*factorial(j) for j,c in enumerate(quotient))
    error = norm/at_minus_one**2
    return Fraction(3,4)+lower/16, Fraction(3,4)+(lower+error)/16


def decimal_interval(a,b,n):
    scale=10**n
    lo=(a.numerator*scale)//a.denominator
    hi=-((-b.numerator*scale)//b.denominator)
    def fmt(i):
        integer, decimals = divmod(i,scale)
        return f'{integer}.{decimals:0{n}d}'
    return fmt(lo),fmt(hi)


def check():
    import math
    from scipy.integrate import quad
    from scipy.optimize import minimize_scalar
    from scipy.special import exp1
    def logphi(x):
        root=math.hypot(1,x)
        return 1-root+math.log1p(root)-math.log(2)
    def ratio(x):
        # x-root = -1/(x+root), avoiding subtraction at large x
        root=math.hypot(1,x)
        return math.exp(1-1/(x+root))*(1+root)/(2*(1+2*x))
    grid=[0.0]+[2.0**(j/8) for j in range(-136,161)]
    ratios=[ratio(x) for x in grid]
    assert all(y<=x+2e-15 for x,y in zip(ratios,ratios[1:]))
    def transformed(a):
        def integral(s):
            rate=1-s
            def g(z):
                w=1+z/rate
                polynomial=w+2+2/w+2/w**2+1/w**3
                return polynomial * math.exp(-z-rate-s/w) / rate
            return quad(g,0,math.inf,epsabs=2e-13,epsrel=1e-13)[0]
        return (1-a*a)**2*math.e*(integral(a)+integral(-a))/16
    # Conditional on sign, the magnitude in the tilted law has rate 1 minus/plus a.
    # Minimize the shifted log-MGF of that law independently at each abscissa.
    def direct(a):
        def half(sign):
            rate=1-sign*a
            def integrand(u):
                if u>45: return 0
                x=sign*u/rate
                def objective(c):
                    h=c+a
                    return math.log1p(-a*a)-math.log1p(-h*h)-c*x
                val=minimize_scalar(objective,bounds=(-1-a,1-a),method='bounded',
                                    options={'xatol':1e-13}).fun
                return math.exp(-u+val)
            return (1+sign*a)/2*quad(integrand,0,45,epsabs=3e-11,epsrel=3e-11)[0]
        return half(-1)+half(1)
    exact=3/4+math.e*exp1(1)/16
    assert abs(exact-transformed(0))<2e-14
    last=1
    for i in range(100):
        a=i/100
        value=transformed(a)
        assert value<=last+1e-14 and math.e/4<=value<=exact+2e-15
        assert abs(value-direct(a))<7e-10
        assert abs(value-direct(-a))<7e-10
        last=value
        if i in (0,25,50,75,90,99): print(f'{a:.2f}  {value:.15f}')
    print('Checked 199 parameter values against independent numerical optimization.')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--order',type=int,default=85)
    parser.add_argument('--digits',type=int,default=14)
    parser.add_argument('--check',action='store_true')
    arguments=parser.parse_args()
    lo,hi=laplace_enclosure(arguments.order)
    print('Certified rational bounds in outward-rounded decimals:',*decimal_interval(lo,hi,arguments.digits))
    if arguments.check: check()
