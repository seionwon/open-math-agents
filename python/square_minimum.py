"""Exact integer certificate for the global minimum of the local square-chord zonoid area.

Coordinates and angular slope endpoints use units 1/Q, midpoint numerators use
units 1/(2Q), and directional masses are rounded down to units 1/Q. The
near-corner patch has a separate analytic proof in square-chords.txt.
"""

Q = 2**30

def angular_grid(parts=16, layers=18):
    edges={0,Q}
    for k in range(1, layers+1):
        low=Q//(2**k)
        edges.update(low+i*low//parts for i in range(parts+1))
    values=sorted(edges)
    return tuple(zip(values, values[1:]))


def directional_masses(x0,x1,y0,y1,bins):
    masses=[]
    for a,b in bins:
        # At each slope r the line has intercepts A=y-r*x and B=y+r*(1-x).
        amin=y0*Q-b*x1
        amax=y1*Q-a*x0
        bmin=y0*Q+a*(Q-x1)
        bmax=y1*Q+b*(Q-x0)
        options=[]
        if amax >= 0 and bmin <= Q*Q:   # endpoints on left and right
            options.append(b*b)
        if amin <= 0 and bmin <= Q*Q:   # endpoints on bottom and right
            options.append(bmin)
        if amax >= 0 and bmax >= Q*Q:   # endpoints on left and top
            options.append(Q*Q-amax)
        assert options and min(options)>=0
        masses.append((a+b, (b-a)*min(options)//(b*b)))
    return masses


def statistics(negative,positive):
    M=T=D=0
    for s,m in [(-a,m) for a,m in reversed(negative)]+positive:
        D+=m*(s*M-T)
        M+=m
        T+=s*m
    return M,T,D


def area_bound(box,bins):
    x0,x1,y0,y1=box
    H=statistics(directional_masses(Q-x1,Q-x0,y0,y1,bins),
                 directional_masses(x0,x1,y0,y1,bins))
    V=statistics(directional_masses(Q-y1,Q-y0,x0,x1,bins),
                 directional_masses(y0,y1,x0,x1,bins))
    denominator=4*Q**4
    numerator=2*Q*(H[2]+V[2])+4*Q*Q*H[0]*V[0]-H[1]*V[1]
    return numerator,denominator


def certify(parts=16, layers=18, maxdepth=18):
    bins=angular_grid(parts,layers)
    stack=[((0,Q//2,0,Q//2),0)]
    checks=corner=certified=deepest=0
    while stack:
        box,depth=stack.pop();x0,x1,y0,y1=box
        if y1<=x0:  # exchange the coordinates; the diagonal belongs to the reflected boxes
            continue
        deepest=max(deepest,depth)
        if max(x1,y1)<=Q//32:
            corner+=1
            continue
        n,den=area_bound(box,bins);checks+=1
        if 12*n>=61*den:
            certified+=1
            continue
        if depth>=maxdepth:
            raise AssertionError((box,depth,n/den,61/12))
        xm=(x0+x1)//2;ym=(y0+y1)//2
        for xa,xb in ((x0,xm),(xm,x1)):
            for ya,yb in ((y0,ym),(ym,y1)):
                stack.append(((xa,xb,ya,yb),depth+1))
    return checks,certified,corner,deepest

if __name__=='__main__':
    print('boxes tested, certified leaves, analytic corner leaves, maximum depth:',certify())
