"""FLINT expansion of the same signed Cramer numerator using division-free minors."""
from functools import cache
from itertools import combinations
from flint import fmpz_mpoly_ctx

@cache
def context(n):
    return fmpz_mpoly_ctx.get(tuple('x'+str(k) for k in range(n)),ordering='deglex')

def setup(rays):
    m=len(rays[0]);R=context(m+len(rays));xs=R.gens()
    W={}
    for i in range(m):
        W[i+1]=xs[i]+sum((v[i]*x for v,x in zip(rays,xs[m:]) if v[i]>0),R.constant(0))
        W[-i-1]=xs[i]+sum((-v[i]*x for v,x in zip(rays,xs[m:]) if v[i]<0),R.constant(0))
    return R,W,sum(W.values(),R.constant(0))

def polynomial(rays,n,method='minor'):
    R,W,total=setup(rays);zero=R.constant(0);one=R.constant(1);sites=range(1-n,n);d=len(sites)
    a=[]
    for x in sites:
        rhs=sum((v*((x+k>=n)-(x+k<=-n)) for k,v in W.items()),zero)
        a.append([rhs if y==0 else total if y==x else -W.get(y-x,zero) for y in sites])
    if method=='bareiss':
        prev=one;sgn=1
        for k in range(d-1):
            i=next((i for i in range(k,d) if a[i][k]),None)
            if i is None:return zero
            if i!=k:a[i],a[k]=a[k],a[i];sgn=-sgn
            for i in range(k+1,d):
                for j in range(k+1,d):
                    v=a[k][k]*a[i][j]-a[i][k]*a[k][j]
                    a[i][j]=v if k==0 else v/prev
            prev=a[k][k]
        return sgn*a[-1][-1]
    prev={0:one}
    for i,row in enumerate(a):
        nxt={}
        for js in combinations(range(d),i+1):
            mask=sum(1<<j for j in js)
            poly=zero
            for t,j in enumerate(js):
                if row[j] and (old:=prev[mask^(1<<j)]):
                    if (i+t)%2:poly=poly-old*row[j]
                    else:poly=poly+old*row[j]
            nxt[mask]=poly
        prev=nxt
    return prev[(1<<d)-1]

def key(e):return sum(int(v)<<(4*i) for i,v in enumerate(e))
def det_coeffs(rays,n):
    return {key(e):int(v) for e,v in polynomial(rays,n).terms()}

if __name__=='__main__':
    from walk_cover import starts,separate,children
    from time import monotonic
    import sys
    m,n=map(int,sys.argv[1:3]);r=next(starts(m))
    while (s:=separate(r)) is not None:r=next(children(r,s))
    t=monotonic();f=polynomial(r,n,sys.argv[3] if len(sys.argv)>3 else 'minor')
    print(len(f),'terms',round(monotonic()-t,3),'seconds value at ones',f(*([1]*(2*m-2))),flush=True)
