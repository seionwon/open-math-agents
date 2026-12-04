"""Central edge resistances of F(a,b) marked by a, b, a^n b a^(-n)."""
from argparse import ArgumentParser
from math import atan, pi, sin, sqrt
from scipy.integrate import quad
from scipy.optimize import brentq


def line_edge(n, w):
    """Unit-step resistance on Z with conductance w on the n-steps."""
    if n < 1 or w < 0:
        raise ValueError("require n>=1 and a nonnegative conductance")
    def integrand(t):
        ratio = n if t == 0 else sin(n*t/2)/sin(t/2)
        return 1/(1+w*ratio*ratio)
    points = [pi*i/n for i in range(1,n)]
    return quad(integrand,0,pi,points=points,limit=max(75,4*n),
                epsabs=2e-12,epsrel=2e-12)[0]/pi


def edges(n):
    local = (lambda w: 2*atan(1/sqrt(w))/pi if w else 1) if n is None else (lambda w: line_edge(n,w))
    w = brentq(lambda s: s/(2-s)-local(s),0,1,xtol=1e-14)
    along = w/(2-w)
    return w, along, 1-along/2


def depth_approximation(n, levels):
    """Use free boundaries after a finite number of generations of lines."""
    h = 0.
    for _ in range(levels):
        w = 2*h
        x = (1-line_edge(n,w))/w if w else n
        h = 1/(2+x/(1-h*x))
    return line_edge(n,2*h)


def check():
    for n in range(1,12):
        w, along, across = edges(n)
        assert 0 < w < 1 and abs(along+2*across-2) < 1e-12
        assert abs(depth_approximation(n,30)-along) < 1e-9
    assert abs(edges(1)[1]-1/sqrt(3)) < 1e-12
    for w in (0.1,0.5,0.9,1.):
        assert abs(line_edge(2,w)-1/sqrt(1+4*w)) < 1e-12
    print("Checked two exact integrals and eleven independently iterated free boundaries.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("--check", action="store_true")
    args=parser.parse_args()
    if args.check:check()
    if args.n is not None and args.n < 1:parser.error("n must be positive")
    print("long-edge conductance, a-edge resistance, b-edge resistance:", *edges(args.n))
