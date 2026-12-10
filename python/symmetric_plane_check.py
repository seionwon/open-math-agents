"""Independent finite checks for the boxed symmetric plane-partition sampler."""
from hashlib import sha256
from itertools import combinations,product
from math import factorial,prod
from random import Random
import json
from symmetric_plane import box_count, determinant, pfaffian, rank, row_count, top_tail, unrank, vandermonde

def upper_triangles(a,c):
    """Enumerate directly in the upper triangle, enforcing west and north bounds."""
    cells = [(i,j) for i in range(a) for j in range(i,a)]
    matrix = [[0]*a for _ in range(a)]
    def visit(k):
        if k == len(cells):
            yield [row[:] for row in matrix]
            return
        i,j = cells[k]
        bound = min(c,matrix[i-1][j] if i else c,matrix[i][j-1] if j>i else c)
        for value in range(bound+1):
            matrix[i][j] = matrix[j][i] = value
            yield from visit(k+1)
    yield from visit(0)

def pf_recursive(a):
    if not a: return 1
    def minor(j):
        keep = [v for v in range(1,len(a)) if v!=j]
        return [[a[x][y] for y in keep] for x in keep]
    return sum((-1)**(j+1)*a[0][j]*pf_recursive(minor(j)) for j in range(1,len(a)))

def main():
    rng=Random(206630)
    count=boxes=0
    for a,max_c in enumerate([5,8,9,5,3,2]):
        for c in range(max_c+1):
            n=box_count(a,c)
            seen=bytearray(n)
            for m in upper_triangles(a,c):
                i=rank(m,c)
                assert not seen[i] and unrank(a,c,i)==m
                seen[i]=1
            assert all(seen) and sum(seen)==n==top_tail(a,c,(),0)
            boxes+=1;count+=n
    print(f'{boxes} small boxes, {count} matrices, all ranks and inverse images verified')
    checks=0
    for a in range(1,6):
        for c in range(7):
            end=a+c
            rows=list(combinations(range(end),a))
            den=prod(factorial(j) for j in range(a))
            prefixes={r[:k] for r in rows for k in range(a+1)}
            for p in prefixes:
                start=p[-1]+1 if p else 0
                for lo in range(start,end+1):
                    mass=sum(vandermonde(z)//den for z in rows
                             if z[:len(p)]==p and (len(p)==a or z[len(p)]>=lo))
                    assert top_tail(a,c,p,lo)==mass
                    checks+=1
    print(f'{checks} Pfaffian prefix/threshold counts matched direct determinant sums')
    checks=0
    for r in range(5):
        for q in range(80):
            x=sorted(rng.sample(range(3*r+4),r+1))
            intervals=[]
            for lo,end in zip(x,x[1:]):
                s=rng.randrange(lo,end);t=rng.randrange(s,end);intervals.append((s,t))
            den=prod(factorial(j) for j in range(r))
            expected=sum(vandermonde(z)//den for z in product(*(range(l,h+1) for l,h in intervals)))
            assert row_count(intervals)==expected
            checks+=1
    print(f'{checks} restricted lower rows matched direct enumeration')
    for n in (0,2,4,6,8):
        for _ in range(25):
            a=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                a[i][j]=rng.randrange(-3,4);a[j][i]=-a[i][j]
            p=pfaffian(a)
            assert p==pf_recursive(a) and p*p==determinant(a)
    print('125 independent Pfaffian recursions and determinant squares checked')
    for a,c in ((12,30),(8,10**6),(5,10**25),(3,10**100),(2,10**300)):
        n=box_count(a,c)
        assert n==top_tail(a,c,(),0)
        i=rng.randrange(n)
        m=unrank(a,c,i)
        assert rank(m,c)==i
        digest=sha256(json.dumps(m,separators=(',',':')).encode()).hexdigest()
        print(f'side={a} height_bits={c.bit_length()} count_bits={n.bit_length()} matrix_sha256={digest}')

if __name__=='__main__':
    main()
