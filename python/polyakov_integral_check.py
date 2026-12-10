"""Independent quadratures for Polyakov's normalized test integral (MO 203935).

Requires SciPy. The first test directly integrates the original complex weight.
The second uses a positive spherical slice. The last uses radial Fourier inversion.
"""
from math import exp, factorial, pi, sqrt
from scipy.integrate import quad
from scipy.special import ive, j1
from scipy.optimize import brentq
import cmath


def bessel_factor(t):
    if abs(t) < 1e-3:
        return 1 - t*t/8 + t**4/192 - t**6/9216
    return 2*j1(t)/t


def normalized_one_site(eps, c, multiplier):
    def amplitude(x):
        z = x - 1j*c
        return multiplier(z) / z**2
    real = quad(lambda x: amplitude(x).real, 0, float("inf"),
                weight="cos", wvar=eps, epsabs=1e-12, limlst=150)[0]
    imag = quad(lambda x: amplitude(x).imag, 0, float("inf"),
                weight="sin", wvar=eps, epsabs=1e-12, limlst=150)[0]
    return -exp(eps*c)*(real-imag)/(pi*eps)


def central_ratio(n, r):
    def f(t):
        return t**3 * bessel_factor(2*r*t) * bessel_factor(2*t/sqrt(n))**n
    # For n>=24, direct integration on subsequent doubled intervals verifies the tail.
    ints = [quad(f, a, b, epsabs=2e-13, limit=500)[0]
            for a,b in [(0,12),(12,24),(24,48),(48,96),(96,192)]]
    assert abs(ints[-1]) < 1e-13
    return exp(2*r*r)*sum(ints)/2


def rate(r):
    # For dimension 4, the derivative of log(2 I_1(s)/s) is I_2(s)/I_1(s).
    if r == 0:
        return 0
    from math import log
    s = brentq(lambda z: ive(2,z)/ive(1,z)-r, 1e-9, 10/(1-r))
    return s*r - (s+log(2*ive(1,s)/s))


if __name__ == "__main__":
    max_moment = max_transform = max_slice = 0
    for eps,c in [(.43,.8),(.7,1.2),(1.1,1.5)]:
        for k in range(7):
            exact = eps**(2*k)/factorial(k+1)
            got = normalized_one_site(eps,c,lambda z:(-1j*eps/z)**k)
            max_moment = max(max_moment, abs(got-exact))
        for u in [0,.03,.5,2,7]:
            t = 2*eps*sqrt(u)
            got = normalized_one_site(eps,c,lambda z:cmath.exp(1j*eps*u/z))
            target = bessel_factor(t)
            slice_value = 2/pi*quad(lambda x:sqrt(1-x*x)*cmath.cos(t*x).real,
                                    -1,1,epsabs=1e-13)[0]
            max_transform=max(max_transform,abs(got-target))
            max_slice=max(max_slice,abs(slice_value-target))
    assert max(max_moment,max_transform,max_slice)<3e-10
    print("maximum absolute errors, original moments / transform / spherical slice",
          *(f"{v:.3g}" for v in (max_moment,max_transform,max_slice)))
    print("N, radius in central units, ratio, N*(1-ratio), predicted limit")
    for n in [24,48,96,192,384,768]:
        for r in [0.,.5,1.]:
            v = central_ratio(n,r)
            expected = 1-2*r*r+2*r**4/3
            print(n,r,f"{v:.12f}",f"{n*(1-v):.9f}",f"{expected:.9f}",sep=",")
        center=central_ratio(n,0)
        assert abs((center-1+1/n)*n*n-1/3)<1/n
    print("fixed r, rate, Gaussian rate")
    for r in [.1,.25,.5,.75,.9]:
        v=rate(r)
        assert v>2*r*r
        print(r,f"{v:.10f}",f"{2*r*r:.10f}",sep=",")
