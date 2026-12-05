"""Minimum-entropy relabelings of cyclic binary Gibbs fields (MO 111568).

python GibbsEntropyChambers.py 4 1/4 1/2 3/4
Use z3-solver for rational chamber feasibility. Add --threshold to check
the three-site transition with python-flint interval arithmetic.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import json
import z3


def configurations(n):
    return list(product((0, 1), repeat=n))


def energy(word):
    return sum(b * word[(i+1) % len(word)] for i, b in enumerate(word))


def energy_counts(n):
    """Count cyclic runs with a distinguished start of a one-run."""
    counts = []
    for e in range(n+1):
        total = int(e == 0) + int(e == n)
        for r in range(1, (n-e)//2+1):
            rooted = n*comb(e+r-1, r-1)*comb(n-e-r-1, r-1)
            assert rooted % r == 0
            total += rooted//r
        counts.append(total)
    return tuple(counts)


def chamber_profiles(n, representatives=None):
    words = configurations(n)
    levels = sorted(energy(w) for w in words)
    assert tuple(levels.count(i) for i in range(n+1)) == energy_counts(n)
    # w_i=x_0+...+x_i, so strict coordinate order reads x_i>0.
    normals = set()
    for signs in product((-1,0,1), repeat=n):
        a = tuple(sum(signs[i:]) for i in range(n))
        if min(a) < 0 < max(a):
            normals.add(max(a, tuple(-c for c in a)))
    x = [z3.Real('x'+str(i)) for i in range(n)]
    planes = [sum(c*v for c,v in zip(a,x)) for a in sorted(normals)]
    solver = z3.SolverFor('QF_LRA')
    solver.add(*(v >= 1 for v in x))
    profiles = Counter()
    def visit(k):
        if solver.check() != z3.sat:
            return
        if k < len(planes):
            for sign in (1,-1):
                solver.push()
                solver.add(sign*planes[k] >= 1)
                visit(k+1)
                solver.pop()
            return
        m = solver.model()
        gaps = [m.eval(v).as_fraction() for v in x]
        weights = [sum(gaps[:i+1]) for i in range(n)]
        def score(w):
            return sum(b*c for b,c in zip(w,weights))
        ranked = sorted(words, key=score)
        assert len({score(w) for w in words}) == 2**n
        profile = tuple(sorted(tuple(sum(w[i] for w,e in zip(ranked,levels) if e==k)
                                    for k in range(n+1)) for i in range(n)))
        profiles[profile] += 1
        if representatives is not None:
            representatives.setdefault(profile, [str(w) for w in weights])
    visit(0)
    return profiles


def optimize(profiles, counts, q):
    assert 0 < q < 1
    n = len(counts)-1
    mass = [q.numerator**e*q.denominator**(n-e) for e in range(n+1)]
    z = sum(v*c for v,c in zip(mass,counts))
    @lru_cache(None)
    def coordinate(v):
        return v**v * (z-v)**(z-v)
    best_score, winners = 0, []
    for profile in profiles:
        margins = [sum(c*v for c,v in zip(row,mass)) for row in profile]
        score = prod(coordinate(v) for v in margins)
        if score > best_score:
            best_score, winners = score, []
        if score == best_score:
            winners.append(profile)
    return winners


def exhaustive_three(q, profiles):
    # Four high-probability words, one low word, all others in the middle.
    words = configurations(3)
    counts = energy_counts(3)
    all_profiles = set()
    for low in range(8):
        for high in combinations([i for i in range(8) if i != low],4):
            levels = [0 if i in high else 3 if i == low else 1 for i in range(8)]
            rows = []
            for j in range(3):
                row = tuple(sum(w[j] for w,e in zip(words,levels) if e==k) for k in range(4))
                rows.append(min(row,tuple(c-v for c,v in zip(counts,row))))
            all_profiles.add(tuple(sorted(rows)))
    assert set(optimize(all_profiles,counts,q)) == set(optimize(profiles,counts,q))


def transition_certificate():
    from flint import arb, ctx
    ctx.prec = 200
    def gap(q):
        z = 4+3*q+q**3
        def h(v):
            x = v/z
            return -x*x.log()-(1-x)*(1-x).log()
        return 3*h(1+2*q+q**3)-2*h(2+q+q**3)-h(3*q+q**3)
    a = arb(6433362571733049)/10**16
    b = arb(6433362571733050)/10**16
    assert gap(a)>0 and gap(b)<0
    return {'q_min':str(a),'q_max':str(b),'T_min':str(-2/a.log()),'T_max':str(-2/b.log()),
            'gap_at_min':str(gap(a)),'gap_at_max':str(gap(b))}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('sites',type=int,choices=range(2,7))
    parser.add_argument('rational_q',nargs='*',type=Fraction)
    parser.add_argument('--threshold',action='store_true')
    args = parser.parse_args()
    profiles = chamber_profiles(args.sites)
    counts = energy_counts(args.sites)
    out = {'sites':args.sites,'energies':counts,'chambers':sum(profiles.values()),'profiles':len(profiles),
           'winners':{str(q):optimize(profiles,counts,q) for q in args.rational_q}}
    if args.sites==3:
        for q in args.rational_q:
            exhaustive_three(q,profiles)
    if args.threshold:
        out['transition'] = transition_certificate()
    print(json.dumps(out,indent=2))
