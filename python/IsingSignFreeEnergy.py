"""Certified magnetization lower bounds for the signed Ising determinant, MO 460013."""
from argparse import ArgumentParser
from itertools import product
from math import comb
from flint import arb, arb_mat, ctx


def magnetization_lower(m):
    if m<2 or m%2:
        raise ValueError('Supply an even side length at least two.')
    law=[arb(1)]
    pi=arb.pi()
    for j in range(1,m//2+1):
        theta=pi*(2*j-1)/(2*m)
        p=(theta/2).sin()**2
        new=[arb(0) for _ in range(len(law)+1)]
        for k,v in enumerate(law):
            new[k]+=v*(1-p)
            new[k+1]+=v*p
        law=new
    assert (sum(law)-1).contains(0)
    relative=arb(0)
    for k,p in enumerate(law):
        q=arb(comb(m,2*k))/2**(m-1)
        assert p>0
        relative+=q*(q/p).log()
    return (-arb(2).log()+relative)/4,law


def optimum_tilt():
    pi=arb.pi()
    def derivative_sign(t):
        return (1-t*t).sqrt()*(pi/2+t.asin())-pi/2
    left,right=10**16//2,99*10**14
    assert derivative_sign(arb(left)/10**16)>0 and derivative_sign(arb(right)/10**16)<0
    while right-left>1:
        mid=(left+right)//2
        v=derivative_sign(arb(mid)/10**16)
        if v>0:left=mid
        elif v<0:right=mid
        else:raise ArithmeticError('Insufficient working precision.')
    a,b=arb(left)/10**16,arb(right)/10**16
    t=arb((a+b)/2,((b-a)/2).upper())
    total=(1-t*t).log()/16
    moments=[arb(1),2/pi]
    power=arb(1)
    terms=1000
    for l in range(1,terms+1):
        if l>=2:moments.append(moments[-2]*(l-1)/l)
        power*=t
        total+=power*moments[l]/(8*l)
    error=(power*t/(8*(terms+1)*(1-t))).upper()
    return (a,b),total+arb(0,error)


def enumerate_free_energy(m):
    pi=arb.pi()
    rows=[[1/(m*(pi*(2*(i-j)+1)/(2*m)).sin()) for j in range(m)] for i in range(m)]
    values=[arb(0) for _ in range(m//2+1)]
    sumlog=arb(0)
    for signs in product((-1,1),repeat=m):
        minus=signs.count(-1)
        if minus%2:continue
        det=arb_mat([[v+(signs[i] if j==i else 0) for j,v in enumerate(row)]
                     for i,row in enumerate(rows)]).det()
        assert det>0
        values[minus//2]+=det/2**m
        sumlog+=det.log()
    actual=-sumlog/2**(m+1)
    lower,law=magnetization_lower(m)
    assert all((x-y).contains(0) for x,y in zip(values,law))
    assert actual.upper()>=lower.lower()
    return actual


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('size',type=int)
    p.add_argument('--enumerate',action='store_true')
    a=p.parse_args()
    ctx.prec=200
    bound,_=magnetization_lower(a.size)
    print('finite-volume lower bound',bound)
    t,b=optimum_tilt()
    print('optimal t interval',*t)
    print('density liminf bound',b)
    if a.enumerate:
        free_energy=enumerate_free_energy(a.size)
        print('enumerated free energy',free_energy)
        if a.size==6:
            example=-arb(3)/32*(4*arb(2)**(arb(2)/3)/3**8*(1025-528*arb(3).sqrt())).log()
            assert (example-2*free_energy).contains(0) and example>free_energy
            print('published six-site example',example)
