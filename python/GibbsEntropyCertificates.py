"""Uniform-in-temperature classification of the four- and five-site Gibbs codes."""
from collections import Counter
from fractions import Fraction
from math import comb
import json
from flint import arb, ctx, fmpz_poly
from GibbsEntropyChambers import chamber_profiles, energy_counts, optimize

qpoly = fmpz_poly([0,1])


def biases(counts, profile):
    rows = []
    for row in profile:
        coefficients = fmpz_poly([c-2*m for c,m in zip(counts,row)])
        quotient, remainder = divmod(coefficients,1-qpoly)
        assert not remainder
        rows.append(quotient)
    return rows


def bernstein_nonnegative(f):
    # Coefficients of (1+t)^d f(t/(1+t)).
    d = f.degree()
    return all(sum(int(f[i])*comb(d-i,k-i) for i in range(k+1)) >= 0 for k in range(d+1))


def dominates(x,y):
    total = fmpz_poly([])
    for a,b in zip(x,y):
        total += a*a-b*b
        if not bernstein_nonnegative(total):
            return False
    return bool(total)  # strict final sum for 0<q<1


def poly_at(p,x):
    y = arb(0)
    for c in reversed(list(p)):
        y = y*x + int(c)
    return y


def interval_result(rows, counts, x, slope):
    """Normalized entropy-deficit difference or its derivative on the whole ball."""
    z = poly_at(counts,x)
    if not z>0:
        return None
    s = (1-x)/z
    ds = -(1+s*poly_at(counts.derivative(),x))/z
    total = arb(0)
    terms = 32
    for sign,poly in rows:
        b = poly_at(poly,x)
        dx = s*b
        r = abs(dx).upper()
        if not r < arb(9)/10:
            return None
        ell,der = arb(0),arb(0)
        for j in reversed(range(terms)):
            c = arb(1)/((2*j+2)*(2*j+1))
            ell = ell*dx**2+c
            if slope and j:
                der = der*dx**2+2*j*c
        ell += arb(0,(r**(2*terms)/((2*terms+2)*(2*terms+1)*(1-r**2))).upper())
        if slope:
            der = dx*der+arb(0,(r**(2*terms-1)/((2*terms+1)*(1-r**2))).upper())
            db = poly_at(poly.derivative(),x)
            total += sign*(2*b*db*ell+b*b*der*(ds*b+s*db))
        else:
            total += sign*b*b*ell
    return total


def verify_interval(rows,counts,lo,hi,sign,slope=False,depth=0):
    # Dyadic endpoints and midpoints are exact inputs to Arb.
    a,b = arb(lo.numerator)/lo.denominator, arb(hi.numerator)/hi.denominator
    ball = arb((a+b)/2,((b-a)/2).upper())
    v = interval_result(rows,counts,ball,slope)
    if v is not None and sign*v > 0:
        return 1
    if depth > 26:
        raise ArithmeticError((str(lo),str(hi),str(v),sign,slope))
    m = (lo+hi)/2
    return (verify_interval(rows,counts,lo,m,sign,slope,depth+1)
            + verify_interval(rows,counts,m,hi,sign,slope,depth+1))


def classify(n):
    reps = {}
    profiles = chamber_profiles(n,reps)
    counts = energy_counts(n)
    reduced = {p:biases(counts,p) for p in profiles}
    for rows in reduced.values():
        assert bernstein_nonnegative(rows[-1])
        assert all(bernstein_nonnegative(a-b) for a,b in zip(rows,rows[1:]))
    finalists = [p for p,rows in reduced.items()
                 if not any(dominates(other,rows) for other in reduced.values())]
    # Verify direct domination by a finalist for each discarded profile.
    assert all(p in finalists or any(dominates(reduced[w],reduced[p]) for w in finalists)
               for p in profiles)
    out = {'sites':n,'chambers':sum(profiles.values()),'profiles':len(profiles)}
    if n==4:
        winner,=finalists
        return dict(out,weights=reps[winner],marginal_counts=winner)
    assert n==5 and len(finalists)==2
    low,=optimize(finalists,counts,Fraction(1,2))
    high,=set(finalists)-{low}
    parts = Counter(tuple(int(v) for v in b) for b in reduced[low])
    parts.subtract(tuple(int(v) for v in b) for b in reduced[high])
    terms = [(sgn,fmpz_poly(list(b))) for b,sgn in parts.items() if sgn]
    z=fmpz_poly(list(counts))
    # First isolate the numerical crossing to a dyadic cell using proof-level
    # sign tests. Monotonicity only on this cell is needed for uniqueness.
    l,r=0,256
    while r-l>1:
        k=(l+r)//2
        val=interval_result(terms,z,arb(k)/256,False)
        if val>0: l=k
        elif val<0: r=k
        else:raise ArithmeticError('ambiguous grid point')
    # Widen the strictly monotone region to avoid unnecessary near-root cells.
    left,right=Fraction(l-8,256),Fraction(r+8,256)
    pieces = [verify_interval(terms,z,Fraction(0),left,1),
              verify_interval(terms,z,left,right,-1,slope=True),
              verify_interval(terms,z,right,Fraction(1),-1)]
    a,b = 0,10**14
    while b-a>1:
        m=(a+b)//2
        v=interval_result(terms,z,arb(m)/10**14,False)
        if v>0:a=m
        elif v<0:b=m
        else:raise ArithmeticError('insufficient precision')
    return dict(out,low_weights=reps[low],high_weights=reps[high],low_marginal_counts=low,
                high_marginal_counts=high,partition=[str(left),str(right)],
                verification_intervals=pieces,threshold=[str(Fraction(a,10**14)),str(Fraction(b,10**14))])


if __name__=='__main__':
    ctx.prec=180
    print(json.dumps([classify(4),classify(5)],indent=2))
