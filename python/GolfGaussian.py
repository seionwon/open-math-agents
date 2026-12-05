"""Gaussian one-dimensional golf. All printed enclosures use Arb (python-flint).

--bounds evaluates lower and upper Bellman envelopes on a rational radius grid.
--constants encloses the log-optimal stroke, drift, boundary value and one-shot optimum.
"""
from argparse import ArgumentParser
from array import array
from fractions import Fraction as Q
from flint import arb, ctx

ctx.prec = 184


def ball(a):
    a = Q(a)
    return arb(a.numerator) / a.denominator


def phi_tail(x):
    return (x / arb(2).sqrt()).erfc() / 2


def density(x):
    return (-(x*x)/2).exp() / (2*arb.pi()).sqrt()


def dawson_scaled(u):
    return (arb.pi()/2).sqrt() * (-u*u/2).exp() * (u/arb(2).sqrt()).erfi()


def log_abs_normal(u):
    """Expectation of log|Z+u|. Bound the alternating tail for 0≤u≤2."""
    if not (u >= 0 and u <= 2):
        raise ValueError("series certified on [0,2]")
    h = -(arb.const_euler()+arb(2).log())/2
    term = u*u
    for k in range(90):
        h += term/(2*k+2)
        term *= -u*u/(2*k+3)
    return h+arb(0,(abs(term)/182).upper())


def optimum(b):
    left, right, scale = 0, 2 << 142, 1 << 142
    def sign(k):
        u = arb(k)/scale
        return (u+b)*dawson_scaled(u)-1
    assert sign(left)<0 and sign(right)>0
    while right-left>1:
        k=(left+right)//2
        s=sign(k)
        if s>0:
            right=k
        elif s<0:
            left=k
        else:
            raise ArithmeticError("increase working precision")
    u=arb(arb(left+right)/(2*scale),arb(right-left)/(2*scale))
    return u,(u+b).log()-log_abs_normal(u)


def one_shot(c,q):
    """Optimal positive fractional magnitude t and the one-attempt hit probability, 0<q<1."""
    w=(1+(1+2*c/q*((1+q)/(1-q)).log()).sqrt())/2
    t=1/w
    return t, hits(c,q,t)


def hits(c,q,t):
    if t==0:
        return arb(1 if q>=1 else 0)
    s=t*c.sqrt()
    return (phi_tail((1-t-q)/s)-phi_tail((1-t+q)/s))


def constants():
    for c0 in (Q(1,100),Q(1,4),Q(1),Q(4),Q(100)):
        c=ball(c0)
        b=1/c.sqrt()
        u,v=optimum(b)
        near=1/(1-phi_tail(b))
        one,p=one_shot(c,ball(Q(1,2)))
        print("c =",c0,"   log-optimal t =",1/(1+c.sqrt()*u),"  strokes per log-unit =",1/v)
        print("boundary value =",near,"  best one-shot t at x=2 =",one,"  hole probability =",p)
    u,v=optimum(arb(0))
    print("c → infinity: u =",u,"  limiting log drift =",v)


WEIGHT=1<<31
HEIGHT=1<<24


def down(x,scale):
    return int((x*scale).lower().floor().unique_fmpz())


def up(x,scale):
    return int((x*scale).upper().ceil().unique_fmpz())


def upper_tail_square(m,s,R):
    """E[X² ; |X|>R], X normal with mean m and standard deviation s>0."""
    def half(a):
        k=(R-a)/s
        return (a*a+s*s)*phi_tail(k)+s*(a+R)*density(k)
    return half(m)+half(-m)


def grid_bounds(c0,division=16,actions=48,rounds=65,octaves=5):
    c=ball(c0)
    radii=sorted({Q(1),*(Q(1)+Q(1,2**k) for k in range(5,13)),
                  *(Q(2**a)*(1+Q(j,division)) for a in range(octaves) for j in range(1,division+1))})
    grid=[ball(q) for q in radii]
    controls=[arb(j)/actions for j in range(actions+1)]
    R=grid[-1]
    lower_rows,upper_rows=[],[]
    for ri,r in zip(radii[1:],grid[1:]):
        # Store exact dyadic lower bounds on tail probabilities for whole control intervals.
        surv=[[] for _ in range(actions)]
        pp=[[] for _ in range(actions+1)]
        for sj,s in zip(radii,grid):
            q=s/r
            # An exact rational comparison handles the mass at t=0.
            vals=[arb(int(sj>=ri))]+[hits(c,q,t) for t in controls[1:]]
            for j,val in enumerate(vals):
                pp[j].append(val)
            if sj<ri:
                star,hmax=one_shot(c,q)
            for j in range(actions):
                if sj>=ri:
                    hi=vals[j]
                elif star<controls[j]:
                    hi=vals[j]
                elif star>controls[j+1]:
                    hi=vals[j+1]
                else:
                    hi=hmax
                surv[j].append(max(0,down(1-hi,WEIGHT)))
        lower_rows.append([array("Q",v) for v in surv])
        row=[]
        for t,cdf in zip(controls[1:],pp[1:]):
            # Upper step on (r_j,r_{j+1}], and (1+c)X² beyond R.
            weights=[max(0,up(v-u,WEIGHT)) for u,v in zip(cdf,cdf[1:])]
            m,s=r*(1-t),r*t*c.sqrt()
            tail=up((1+c)*upper_tail_square(m,s,R),HEIGHT)
            row.append((array("Q",weights),tail))
        upper_rows.append(row)
    boundary=1/(1-phi_tail(1/c.sqrt()))
    lower=[down(boundary,HEIGHT)]*len(grid)
    upper=[up((1+c)*r*r,HEIGHT) for r in grid[1:]]
    for _ in range(rounds):
        delta=[lower[0]]+[y-x for x,y in zip(lower,lower[1:])]
        newL=lower[:]
        newU=upper[:]
        for i,(lo,hi) in enumerate(zip(lower_rows,upper_rows)):
            value=HEIGHT+min(sum(a*b for a,b in zip(delta,weights)) for weights in lo)//WEIGHT
            newL[i+1]=max(newL[i],lower[i+1],value)
            value=HEIGHT+min((sum(a*b for a,b in zip(upper,weights))+WEIGHT-1)//WEIGHT+tail
                             for weights,tail in hi)
            newU[i]=min(upper[i],value)
        for i in reversed(range(len(newU)-1)):
            newU[i]=min(newU[i],newU[i+1])
        assert all(a<=b for a,b in zip(newL[1:],newU))
        lower,upper=newL,newU
    print("c =",c0,"radii =",len(grid),"control intervals =",actions,"sweeps =",rounds)
    for i,ri in enumerate(radii[1:],start=1):
        if ri in (Q(4097,4096),Q(17,16),Q(5,4),Q(3,2),Q(2),Q(4),Q(8),Q(16)):
            print(f"x={str(ri):>10}  {float(Q(lower[i],HEIGHT)):.10f} .. {float(Q(upper[i-1],HEIGHT)):.10f}",
                  f" (exact endpoints {lower[i]}/{HEIGHT}, {upper[i-1]}/{HEIGHT})")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--bounds",action="store_true")
    p.add_argument("--constants",action="store_true")
    p.add_argument("--division",type=int,default=16)
    p.add_argument("--actions",type=int,default=48)
    p.add_argument("--rounds",type=int,default=65)
    args=p.parse_args()
    if args.constants: constants()
    if args.bounds: grid_bounds(Q(1),args.division,args.actions,args.rounds)
    if not (args.bounds or args.constants): p.print_help()
