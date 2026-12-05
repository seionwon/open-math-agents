"""Certified CDF of the kth largest absolute coordinate of a uniform real unit vector.

The input u is the SQUARED coordinate cutoff. The cap expansion uses exact
rational polynomials and Arb interval bounds. Optional integer-lattice counts
independently enclose the CDF. Requires python-flint.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, factorial
from flint import arb, ctx, fmpq, fmpq_poly, fmpz_poly


def cap_probability(n, j, u, terms):
    """Probability that j specified squared coordinates all exceed u."""
    r = 1-j*u
    if r <= 0:
        return arb(0)
    a = u+r
    lam = r/a
    alpha = fmpq(n+j,2)
    t = fmpq_poly([1,-1])
    polynomial = fmpq_poly([1])
    power = fmpq_poly([1])
    coeff = fmpq(1)
    for l in range(1,terms+1):
        coeff *= fmpq(2*l-1,2*l)
        power *= lam*t
        polynomial += coeff*power
    # Dirichlet moments cancel the coordinate factorials in the
    # exponential generating polynomial; only total degree remains.
    mixed = fmpq_poly([v*factorial(i) for i,v in enumerate(polynomial)])**j
    moment = fmpq(0)
    rising = fmpq(1)
    for i,c in enumerate(mixed):
        if i:
            rising *= alpha+i-1
        moment += c/rising
    tail = arb(coeff*fmpq(2*terms+1,2*terms+2)*lam**(terms+1)/(1-lam))
    error = j*tail*arb(1-lam)**(-arb(j-1)/2)
    factor = (arb(fmpq(n,2)).gamma()/(arb.pi()**(arb(j)/2)*arb(alpha).gamma())
              *arb(r)**(arb(alpha)-1)*arb(a)**(-arb(j)/2))
    return factor*(arb(moment)+arb(0,error.upper()))


def sphere_cdf(n, k, u, terms=80):
    u = fmpq(u.numerator,u.denominator)
    if n<1 or not 1<=k<=n or not 0<=u<=1 or terms<0:
        raise ValueError('Supply positive dimension, valid rank and a squared cutoff in [0,1].')
    if n==1:
        return arb(int(u>=1))
    if not u:
        return arb(0)
    if k*u>=1:
        return arb(1)
    tail = arb(0)
    for j in range(k,n+1):
        if j*u>=1:
            break
        tail += (-1)**(j-k)*comb(j-1,k-1)*comb(n,j)*cap_probability(n,j,u,terms)
    return 1-tail


def lattice_count(n,k,u,m,inner):
    """Count necessary or sufficient boxes, grouped by radial energy.

    A coordinate's integer upper-corner magnitude is d. The interval of its
    possible magnitudes is bounded by max(0,d-1) and d+1 in mesh units.
    """
    max_energy=m*m-1
    radius=lambda d: (d+1)**2 if inner else max(0,d-1)**2
    tested=lambda d: max(0,d-1)**2 if inner else (d+1)**2
    dmax=m-2 if inner else m
    if dmax<0:
        return 0
    groups={}
    threshold=0
    for total in range(max_energy+1):
        while threshold<=dmax and tested(threshold)*u.denominator<=u.numerator*total:
            threshold+=1
        groups.setdefault(threshold,[]).append(total)
    ans=0
    for threshold, totals in groups.items():
        small,big=fmpz_poly([]),fmpz_poly([])
        for d in range(dmax+1):
            p=big if d>=threshold else small
            e=radius(d)
            p[e]=p[e]+(1 if d==0 else 2)
        keep=fmpz_poly([])
        for j in range(k,n+1):
            keep+=comb(n,j)*(small**(n-j)*big**j).truncate(max_energy+1)
        ans+=sum(int(keep[t]) for t in totals)
    return ans


def lattice_bounds(n,k,u,m):
    if n==1 or u==0 or k*u>=1:
        if n==1:return (Fraction(int(u==1)),)*2
        return (Fraction(int(k*u>=1)),)*2
    lower_ball=lattice_count(n,0,u,m,True)
    upper_ball=lattice_count(n,0,u,m,False)
    lower_tail=lattice_count(n,k,u,m,True)
    upper_tail=lattice_count(n,k,u,m,False)
    return (max(Fraction(0),1-Fraction(upper_tail,lower_ball)) if lower_ball else Fraction(0),
            min(Fraction(1),1-Fraction(lower_tail,upper_ball)))


def checks():
    ctx.prec=180
    def agrees(a,b):
        assert (a-b).contains(0),(a,b)
    agrees(sphere_cdf(2,2,Fraction(1,4),140),arb(2)/3)
    agrees(sphere_cdf(2,1,Fraction(3,4),50),arb(1)/3)
    x=arb(3).sqrt()/2
    agrees(sphere_cdf(3,1,Fraction(3,4)),3*x-2)
    for cutoff in (Fraction(1,5),Fraction(1,3),Fraction(1,2),Fraction(3,4)):
        vals=[sphere_cdf(3,j,cutoff,90) for j in (1,2,3)]
        agrees(sum(vals),3*arb(fmpq(cutoff.numerator,cutoff.denominator)).sqrt())
        for k,v in enumerate(vals,1):
            lo,hi=lattice_bounds(3,k,cutoff,16)
            assert v.upper()>=arb(fmpq(lo.numerator,lo.denominator))
            assert v.lower()<=arb(fmpq(hi.numerator,hi.denominator))
    from itertools import product
    for n,m in ((2,4),(3,5)):
        u=Fraction(1,3)
        for inner in (True,False):
            direct=[0]*(n+1)
            for z in product(range(-m,m+1),repeat=n):
                ds=[abs(v) for v in z]
                energy=sum((v+1 if inner else max(0,v-1))**2 for v in ds)
                if energy>=m*m:continue
                j=sum((max(0,v-1) if inner else v+1)**2>u*energy for v in ds)
                for k in range(j+1):direct[k]+=1
            assert direct==[lattice_count(n,k,u,m,inner) for k in range(n+1)]


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('dimension',type=int)
    p.add_argument('rank',type=int)
    p.add_argument('squared_cutoff',type=Fraction)
    p.add_argument('--terms',type=int,default=80)
    p.add_argument('--mesh',type=int)
    p.add_argument('--checks',action='store_true')
    a=p.parse_args()
    ctx.prec=180
    if a.checks:checks()
    print(sphere_cdf(a.dimension,a.rank,a.squared_cutoff,a.terms))
    if a.mesh:
        print(*(str(v) for v in lattice_bounds(a.dimension,a.rank,a.squared_cutoff,a.mesh)))
