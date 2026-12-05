"""Certified eigenvalues of exp(-(x-y)^2/2) on the interval [-L,L].

Requires python-flint. The source and output windows may differ: L is half
the length of their intersection. The optional density normalization is
applied after the unnormalized eigenvalues are enclosed.
"""
from fractions import Fraction
from math import factorial
from flint import arb, ctx, fmpq


def ball(q):
    q = Fraction(q)
    return arb(fmpq(q.numerator, q.denominator))


def moment_blocks(L, n):
    """Gram matrices for the even and odd Gaussian-polynomial features."""
    ell = ball(L)
    moments = [arb.pi().sqrt()*ell.erf()]
    for p in range(2, 2*n, 2):
        moments.append((p-1)*moments[-1]/2 - ell**(p-1)*(-ell*ell).exp())
    norm = [arb(factorial(i)).sqrt() for i in range(n)]
    return [[[moments[(i+j)//2]/(norm[i]*norm[j]) for j in range(p,n,2)]
             for i in range(p,n,2)] for p in (0,1)]


def inertia_above(block, shift):
    """Sylvester inertia via interval LDLᵀ. Reject an ambiguous pivot."""
    a = [row.copy() for row in block]
    for i in range(len(a)):
        a[i][i] -= shift
    count = 0
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot > 0:
            count += 1
        elif not pivot < 0:
            raise ArithmeticError("increase precision or perturb the test shift")
        for i in range(k+1, len(a)):
            q = a[i][k]/pivot
            for j in range(k+1, i+1):
                a[i][j] -= q * a[j][k]
    return count


def spectrum(L, count, n=20, bits=54):
    """Rational enclosures, in descending order, for the infinite operator."""
    L = Fraction(L)
    if L <= 0 or not 1 <= count <= n:
        raise ValueError("positive half-length and 1 <= count <= truncation order required")
    blocks = moment_blocks(L,n)
    tail = 2*L * L**(2*n)/factorial(n)
    for index in range(1, count+1):
        lo, hi = Fraction(0), 2*L
        for _ in range(bits):
            mid = (lo+hi)/2
            inertia = sum(inertia_above(b,ball(mid)) for b in blocks)
            if inertia >= index:
                lo = mid
            else:
                hi = mid
        yield lo, hi+tail


if __name__ == "__main__":
    ctx.prec = 340
    for index,(lo,hi) in enumerate(spectrum(1,6),1):
        enclosure = ball(lo).union(ball(hi))
        print(f"{index}  {enclosure.str(15)}  normalized  {(enclosure/(2*arb.pi()).sqrt()).str(15)}")
