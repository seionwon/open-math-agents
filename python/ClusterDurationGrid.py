"""Sharp Hawkes cluster-duration bounds for delay densities with given bin masses.

Use exact rational offspring mean and bin probabilities. The jth result is the
CDF at t=j times the bin width. Unlisted upper-tail bins may have any density.
Requires python-flint. Example: python ClusterDurationGrid.py 1 1/4 1/4 1/4 1/4
"""
from fractions import Fraction
from itertools import product
from flint import arb, ctx, fmpq


def exact(x):
    f = Fraction(x)
    return arb(fmpq(f.numerator, f.denominator))


def isolate(residual, right=Fraction(1), bits=112):
    """Bracket the first zero with negative sign to its left and positive to its right."""
    lo, hi = Fraction(0), right
    for _ in range(bits):
        # Try quarter points if interval input makes a midpoint's sign ambiguous.
        for mid in ((lo+hi)/2, (3*lo+hi)/4, (lo+3*hi)/4):
            value = residual(exact(mid))
            if value < 0:
                lo = mid
                break
            if value > 0:
                hi = mid
                break
            if value == 0:
                return exact(mid)
        else:
            break
    return exact(lo).union(exact(hi))


def bounds(eta, bin_masses, bits=112):
    """Return an outward-rounded (lower,upper) pair at times 0,Δ,...,NΔ."""
    eta = Fraction(eta)
    masses = [Fraction(p) for p in bin_masses]
    if eta < 0:
        raise ValueError('a negative parameter would give a CDF greater than one at zero')
    if any(p < 0 for p in masses) or sum(masses) > 1:
        raise ValueError('bin masses must be nonnegative with sum at most one')
    if bits < 24:
        raise ValueError('at least 24 bisection steps are required')
    if eta == 0:
        return [(arb(1), arb(1)) for _ in range(len(masses)+1)]
    ctx.prec = max(160, 2*bits+64, eta.denominator.bit_length()+bits+64)
    rate = exact(eta)
    q = (isolate(lambda u: u-((u-1)*rate).exp(), right=1/eta, bits=bits+40)
         if eta > 1 else arb(1))
    subcritical = rate*q
    p = [exact(x) for x in masses]
    lower = [(-subcritical).exp()]
    # Strict CDF at zero of a nonnegative rounded duration is zero.
    upper_strict = [arb(0)]
    atom = (-rate).exp()
    answer = [(atom.lower(), atom.upper())]
    seen_positive = False
    for j in range(1,len(masses)+1):
        low_sum = sum((p[i]*lower[j-1-i] for i in range(j)), arb(0))
        lower.append(((low_sum-1)*subcritical).exp())
        known = sum((p[i]*upper_strict[j-i] for i in range(1,j)), arb(0))
        a, b = (known-1)*subcritical, p[0]*subcritical
        if eta == 1 and masses[0] == 1:
            u = arb(1)
        elif masses[0] == 0:
            u = a.exp()
        else:
            u = isolate(lambda z: z-(a+b*z).exp(), bits=bits)
        upper_strict.append(u)
        seen_positive = seen_positive or masses[j-1] > 0
        if seen_positive:
            lo, hi = (q*lower[j]).lower(), (q*u).upper()
            # The previous lower bound also applies at a later time.
            answer.append((max(answer[-1][0],lo),hi))
        else:
            answer.append((atom.lower(),atom.upper()))
    # A later upper bound applies at each earlier time as well.
    for j in range(len(answer)-2,-1,-1):
        answer[j] = (answer[j][0],min(answer[j][1],answer[j+1][1]))
    return answer


def self_test():
    # Uniform(0,1) has the closed form exp(-eta)/(1-eta*x*exp(-eta)) at 0<=x<=1.
    tested = 0
    for eta, bins in product([Fraction(1,5),Fraction(9,10),1,Fraction(11,10),2,4], [4,16,48]):
        result = bounds(eta, [Fraction(1,bins)]*bins)
        e = exact(eta)
        atom = (-e).exp()
        for j,(lo,hi) in enumerate(result):
            truth = atom/(1-e*exact(Fraction(j,bins))*atom)
            assert lo <= truth.upper() and hi >= truth.lower(), (eta,bins,j,lo,truth,hi)
            if j:
                assert lo < truth < hi
            tested += 1
    # Check monotonicity, refinement at all common positive mesh points, and the
    # deterministic endpoint cases where all delays exceed the current horizon.
    for eta in (Fraction(1,3),1,Fraction(7,3)):
        distribution = [Fraction(v,16) for v in [0,1,1,3,6,3,2,0]]
        fine = [z/2 for z in distribution for _ in range(2)]
        coarse = bounds(eta,distribution)
        refined = bounds(eta,fine)
        for j in range(1,len(coarse)):
            cl,cu=coarse[j]; fl,fu=refined[2*j]
            rounding = arb(2)**-85
            assert cl <= fl+rounding
            assert fu <= cu+rounding
            assert coarse[j-1][0] <= cl or coarse[j-1][0].overlaps(cl)
            assert coarse[j-1][1] <= cu or coarse[j-1][1].overlaps(cu)
            tested += 1
    for eta in (Fraction(1,2),1,2):
        atom=(-exact(eta)).exp()
        for lo,hi in bounds(eta,[0]*6):
            assert lo <= atom.upper() and atom.lower() <= hi
            tested += 1
    for lo,hi in bounds(1,[1,0,0])[1:]:
        assert hi == 1 and lo < 1
        tested += 1
    print(f'{tested} finite-grid and closed-form checks passed')
    for bins in (8,16,32,64):
        lo,hi=bounds(1,[Fraction(1,bins)]*bins)[-1]
        print(f'uniform critical kernel, x=1, {bins} bins: {float(lo):.9f} <= F(1) <= {float(hi):.9f}')


if __name__ == '__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('eta',type=Fraction,nargs='?')
    p.add_argument('masses',type=Fraction,nargs='*')
    p.add_argument('--check',action='store_true')
    p.add_argument('--bits',type=int,default=112)
    args=p.parse_args()
    if args.check:
        self_test()
    elif args.eta is None or not args.masses:
        p.error('give eta and at least one bin mass or --check')
    else:
        for j,(lo,hi) in enumerate(bounds(args.eta,args.masses,args.bits)):
            print(j, lo.str(22), hi.str(22))
