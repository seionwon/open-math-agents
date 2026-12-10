"""Check the support-size recurrence by direct finite-field companion arrays."""
from itertools import combinations
from math import comb,prod

P=1000000007

def poly(roots):
    f=[1]
    for z in roots:
        g=[0]*(len(f)+1)
        for i,v in enumerate(f):g[i]=(g[i]-z*v)%P;g[i+1]=(g[i+1]+v)%P
        f=g
    return f

def rate_sets(roots,sizes):
    for size in sizes:
        if not 0<=size<=len(roots):continue
        for left in combinations(range(len(roots)),size):
            yield prod(pow(z,-1,P) if i in left else z for i,z in enumerate(roots))%P

def rates(a,roots,centered):
    if centered:
        yield from rate_sets(roots,[a-2,a-1,a])
        for i in range(len(roots)):yield from rate_sets(roots[:i]+roots[i+1:],[a-2,a-1])
    else:
        yield from rate_sets(roots,[a-1,a])
        for i in range(len(roots)):yield from rate_sets(roots[:i]+roots[i+1:],[a-1])

def det(A):
    A=[r[:] for r in A];d=1
    for i in range(len(A)):
        k=next((k for k in range(i,len(A)) if A[k][i]),None)
        if k is None:return 0
        if i!=k:A[i],A[k]=A[k],A[i];d=-d
        x=A[i][i];d=d*x%P;inv=pow(x,-1,P)
        for k in range(i+1,len(A)):
            s=A[k][i]*inv%P
            for j in range(i+1,len(A)):A[k][j]=(A[k][j]-s*A[i][j])%P
    return d%P

def verify(a,roots,centered):
    total=[1]*(2 if centered else 1)+roots
    d=len(total);b=d-a;assert min(a,b)>0
    f=poly(total);q=poly(list(rates(a,roots,centered)))
    K=comb(d,a)+(d-(3 if centered else 1))*comb(d-2,a-1)
    assert len(q)==K+1 and q[0]
    E={i:[int(i==j) for j in range(d)] for i in range(d)}
    for i in range(K+31):
        E[i+d]=[-sum(f[j]*E[i+j][k] for j in range(d))%P for k in range(d)]
    for i in range(-1,-K-31,-1):
        E[i]=[-pow(f[0],-1,P)*sum(f[j]*E[i+j][k] for j in range(1,d+1))%P for k in range(d)]
    def augmented(n):
        left=[E[x]+[1] for x in range(1-n-a,1-n)]
        right=[E[x]+[-1] for x in range(n,n+b)]
        return det(left+right+[E[0]+[0]])
    values={n:augmented(n) for n in range(-9,K+12)}
    assert any(values.values()),'choose a nonsymmetric check instance'
    for n in range(-9,12):
        assert sum(q[j]*values[n+j] for j in range(K+1))%P==0
    return K

if __name__=='__main__':
    cases=[(2,[2,3,5],True),(3,[2,2,5,5],True),(2,[3,3,3,7],True),
           (3,[2,3,5,7],False),(3,[1,2,2,5,5],False),(4,[2,3,5,7,11,13],True)]
    result=[verify(*c) for c in cases]
    print('Degrees',result,';',21*len(cases),'full recurrence checks on independent augmented determinants.')
