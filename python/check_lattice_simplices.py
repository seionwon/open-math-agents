"""Independent small-dimensional check using vertex coordinates and row Hermite forms."""
from itertools import product, permutations
from LatticeSimplices import counts_for_volume


def factorizations(total,d):
    if d==0:
        if total==1:
            yield ()
        return
    for a in range(1,total+1):
        if total%a==0:
            for rest in factorizations(total//a,d-1):
                yield (a,)+rest


def triangular(total,d):
    for diagonal in factorizations(total,d):
        upper=[(i,j) for j in range(d) for i in range(j)]
        for values in product(*(range(diagonal[j]) for _,j in upper)):
            a=[[diagonal[i] if i==j else 0 for j in range(d)] for i in range(d)]
            for (i,j),v in zip(upper,values):
                a[i][j]=v
            yield tuple(map(tuple,a))


def row_hermite(matrix):
    a=list(map(list,matrix)); d=len(a)
    for j in range(d):
        for i in range(j+1,d):
            while a[i][j]:
                quotient=a[j][j]//a[i][j]
                a[j],a[i]=a[i],[v-quotient*w for v,w in zip(a[j],a[i])]
        if a[j][j]<0:
            a[j]=[-v for v in a[j]]
        assert a[j][j]>0
        for i in range(j):
            quotient=a[i][j]//a[j][j]
            a[i]=[v-quotient*w for v,w in zip(a[i],a[j])]
    return tuple(map(tuple,a))


def count_geometric(volume,d):
    remaining=set(triangular(volume,d)); count=0
    while remaining:
        a=next(iter(remaining))
        vertices=[(0,)*d, *zip(*a)]
        for perm in permutations(vertices):
            m=[[x[i]-perm[0][i] for x in perm[1:]] for i in range(d)]
            remaining.discard(row_hermite(m))
        count+=1
    return count


if __name__=='__main__':
    cases=0
    for q in range(1,13):
        mx=4 if q<=8 else 3
        actual,coefficient=counts_for_volume(q,mx)
        refs=[count_geometric(q,d) for d in range(mx+1)]
        if actual!=refs:raise AssertionError((q,actual,refs))
        print('volume',q,'dimensions 0..'+str(mx),actual,'leading',coefficient,flush=True)
        cases+=mx+1
    print(cases,'independent Hermite-normal-form comparisons passed')
