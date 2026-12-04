"""Exact two-bit calibration and finite-sample minimax checks. Standard library."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb


def calibrate(p, q):
    """Given null success p and alternative success >=q, return rejection
    probabilities conditional on observing zero, one, or two successes."""
    p, q = Q(p), Q(q)
    if not 0 <= p <= q <= 1:
        raise ValueError('the two rates must satisfy 0 <= p <= q <= 1')
    if p+q == 1:
        return Q(0), Q(1, 2), Q(1)
    if p+q > 1:
        return tuple(1-z for z in reversed(calibrate(1-q, 1-p)))
    den = (1-p)*(1-q)
    return (1-p-q)**2/(2*den), 1-(p*(1-p)+q*(1-q))/(4*den), Q(1)


def reject(rule, x):
    u, v, w = rule
    return u*(1-x)**2+2*v*x*(1-x)+w*x*x


def exact_binary_risk(p, q, trials):
    """Minimax of two simple laws, from their complete randomized likelihood-ratio ROC."""
    p, q = Q(p), Q(q)
    a = [comb(trials,i)*p**i*(1-p)**(trials-i) for i in range(trials+1)]
    b = [comb(trials,i)*q**i*(1-q)**(trials-i) for i in range(trials+1)]
    for t in range(trials+1):
        alpha, beta = sum(a[t+1:]), sum(b[:t+1])
        if a[t]+b[t] == 0:
            continue
        mix = (beta-alpha)/(a[t]+b[t])
        if 0 <= mix <= 1:
            return alpha+mix*a[t]
    raise AssertionError('missing ROC intersection')


def checks():
    pairs = 0
    for j in range(41):
        for k in range(j, 41):
            p, q = Q(j,40), Q(k,40)
            rule = calibrate(p,q)
            u,v,w = rule
            assert 0 <= u <= v <= w <= 1
            target = (1+p-q)/2
            assert reject(rule,p) == target and reject(rule,q) == 1-target
            assert exact_binary_risk(p,q,2) <= target <= exact_binary_risk(p,q,1)
            assert reject(rule,(1+q)/2) >= 1-target
            pairs += 1
    for k in range(1, 50):
        eta = Q(k,100)
        difference = 1-2*eta
        assert exact_binary_risk(0,difference,1) > eta
        assert exact_binary_risk(0,difference,2) <= eta
        assert exact_binary_risk(eta,1-eta,2) == eta
    print(f'{pairs} rational binary pairs and 49 sharpness examples verified')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('rates',nargs='*')
    args = parser.parse_args()
    if args.check:
        checks()
    if args.rates:
        if len(args.rates) != 2:
            parser.error('give the null and minimum alternative rejection rates')
        p,q = map(Q,args.rates)
        rule = calibrate(p,q)
        print('reject at counts 0,1,2:', ', '.join(map(str,rule)))
        print('two errors at endpoints:',reject(rule,p),1-reject(rule,q))
    if not args.rates and not args.check:
        parser.error('supply two rates or --check')
