"""Exact leading narrow coefficient and numerical parity for a marked odd cycle."""
from math import comb, isqrt
import mpmath as mp


def leading(d, steps):
    if d < 3 or d % 2 != 1 or steps < 1:
        raise ValueError('odd d >= 3 and M >= 1 required')
    b = (d-1)//2
    h,r = divmod(b,steps)
    energy = (steps-r)*h*h + r*(h+1)**2
    if steps <= b:
        multiplicity = comb(steps,r)
    else:
        multiplicity = sum(comb(t-1,b-1) for t in range(b,steps+1) if (steps-t)%2 == 0)
    return energy,multiplicity


def odd_path_coefficients(d, steps, cutoff):
    """Unnormalized integer coefficients for odd visits and fixed maximum energy."""
    mark=(d-1)//2
    table={(0,0,0):1}
    bound=isqrt(cutoff)
    jumps=[(j,j*j) for j in range(-bound,bound+1)]
    for _ in range(steps):
        new={}
        for (old,parity,energy),count in table.items():
            for j,cost in jumps:
                if cost+energy>cutoff:continue
                state=(old+j)%d
                key=(state,parity^(state==mark),energy+cost)
                new[key]=new.get(key,0)+count
        table=new
    result=[0]*(cutoff+1)
    for (_,parity,energy),count in table.items():
        if parity:result[energy]+=count
    return result


def wrapped(d, xi):
    scale=d*xi*xi
    cutoff=int(mp.ceil(mp.sqrt(-mp.log(mp.eps**2)*scale/mp.pi)))+2
    weights=[mp.mpf(0)]*d
    for j in range(-cutoff,cutoff+1):
        weights[j%d]+=mp.exp(-mp.pi*j*j/scale)
    total=sum(weights)
    return [x/total for x in weights]


def direct_odd(d,steps,xi,start=0):
    p=wrapped(d,xi);mark=(d-1)//2
    even=[mp.mpf(0)]*d;odd=even[:];even[start]=1
    for _ in range(steps):
        e=[mp.mpf(0)]*d;o=e[:]
        for k,w in enumerate(p):
            for x in range(d):
                y=(x+k)%d
                if y==mark:
                    e[y]+=w*odd[x];o[y]+=w*even[x]
                else:
                    e[y]+=w*even[x];o[y]+=w*odd[x]
        even,odd=e,o
    return sum(odd)


def fourier(d,xi):
    scale=xi*xi/d
    cutoff=int(mp.ceil(mp.sqrt(-mp.log(mp.eps**2)/(mp.pi*scale))))+2
    weights=[mp.mpf(0)]*d
    for k in range(-cutoff,cutoff+1):
        weights[k%d]+=mp.exp(-mp.pi*scale*k*k)
    return [x/weights[0] for x in weights]


def spectrum(d,xi,start):
    """Reflection groups a Fourier mode with its conjugate. Use sufficient precision
    to separate remaining distinct eigenvalues from zero and from each other."""
    values=fourier(d,xi)
    mark=(d-1)//2
    grouped={}
    for j in range((d+1)//2):
        v=values[j]
        count=1 if j==0 else 2
        m,c=grouped.get(v,(0,mp.mpf(0)))
        grouped[v]=m+count,c+count*mp.cos(2*mp.pi*j*(start-mark)/d)
    poles=sorted(grouped)
    def f(x):
        return 1+2*sum(m*v/(x-v) for v,(m,_) in grouped.items())/d
    res=[]
    for lo,hi in zip([-1]+poles,poles):
        left,right=mp.mpf(lo),mp.mpf(hi)
        for _ in range(mp.mp.prec+12):
            x=(left+right)/2
            if x==left or x==right:break
            if f(x)>0:left=x
            else:right=x
        x=(left+right)/2
        if x in grouped:
            raise ArithmeticError('insufficient precision to separate poles')
        derivative=-2*sum(m*v/(x-v)**2 for v,(m,_) in grouped.items())/d
        bx=sum(c*v/(x-v) for v,(_,c) in grouped.items())/d
        res.append((x,-2*bx/((x-1)*derivative)))
    return res


def broad_first(d,steps,start):
    if steps==0:return mp.mpf(0)
    alpha=1-mp.mpf(2)/d
    c=mp.cos(2*mp.pi*(start-(d-1)//2)/d)
    return -4*c*alpha**(steps-1)/d+8*(steps-1)*alpha**(steps-2)/d**2


def large_dimension(d,steps,xi):
    return (4*mp.cosh(mp.pi/(2*steps*xi*xi))/(xi*mp.sqrt(steps*d))*
            mp.exp(-mp.pi*(d*d+1)/(4*steps*d*xi*xi)))


def audit():
    count=0
    for d in range(3,26,2):
        for steps in range(1,16):
            e,k=leading(d,steps);series=odd_path_coefficients(d,steps,e+2)
            assert not any(series[:e]) and series[e]==k
            count+=1
    print(f'Exact integer odd-path series: {count} horizons and dimensions.',flush=True)
    mp.mp.dps=100
    checks=0
    for d in (3,5,7,11):
        for xi in map(mp.mpf,('0.6','1.1','2.0')):
            for x in (0,(d-1)//2):
                spec=spectrum(d,xi,x)
                assert abs(sum(c for _,c in spec)-1)<mp.mpf('1e-55')
                assert 0 < -spec[0][0] < spec[-1][0] < 1 and spec[-1][1]>0
                if x==(d-1)//2:assert all(c>0 for _,c in spec)
                for steps in (1,2,5,20):
                    exact=1-2*direct_odd(d,steps,xi,x)
                    spectral=sum(c*t**steps for t,c in spec)
                    assert abs(exact-spectral)<mp.mpf('1e-55')
                    checks+=1
    print(f'Dense transition vs secular sum: {checks} comparisons, absolute error < 1e-55.',flush=True)
    for d in (3,5,9):
        q=mp.mpf('1e-9')
        xi=mp.sqrt(-d*mp.log(q)/mp.pi)
        for steps in (1,2,7):
            for x in range(d):
                diff=1-2*direct_odd(d,steps,xi,x)
                alpha=1-mp.mpf(2)/d
                assert abs((diff-alpha**steps)/q-broad_first(d,steps,x))<10*q
    print('First broad correction: 51 start/dimension/horizon checks.',flush=True)
    for d,steps in ((5,7),(11,3),(15,7),(19,6)):
        rho=mp.mpf('1e-8')
        xi=mp.sqrt(-mp.pi/(d*mp.log(rho)))
        e,k=leading(d,steps)
        quot=direct_odd(d,steps,xi)/(k*rho**e)
        assert abs(quot-1)<300*rho
        print('narrow d, M, energy, count, observed/predicted',d,steps,e,k,mp.nstr(quot,12))
    for d in (31,61,121):
        steps=4;xi=mp.mpf('0.8')
        ratio=2*direct_odd(d,steps,xi)/large_dimension(d,steps,xi)
        print('large-d d, observed/predicted',d,mp.nstr(ratio,22))
        if d==121:assert abs(1-ratio)<mp.mpf('1e-5')


if __name__=='__main__':audit()
