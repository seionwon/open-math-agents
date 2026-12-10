"""Independent exhaustive finite-field test of collinear_curves. Run from its directory."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from collinear_curves import counts, split_intersection, connected, cut_bounds, divisors, squarefree_counts
from fractions import Fraction


def digits(n, p, width):
    out = []
    for _ in range(width):
        n, digit = divmod(n, p)
        out.append(digit)
    return out


def encode(a, p):
    n = 0
    for x in reversed(a):
        n = n*p + x
    return n


def remainder(a, b, p):
    a = list(a)
    for i in range(len(a)-1, len(b)-2, -1):
        c = a[i]
        for j, x in enumerate(b):
            a[i-len(b)+1+j] = (a[i-len(b)+1+j] - c*x) % p
    return a[:len(b)-1]


class Field:
    def __init__(self, p, e):
        self.p, self.e, self.q = p, e, p**e
        if e == 1:
            self.mod = [0, 1]
        else:
            for low in product(range(p), repeat=e):
                f = list(low) + [1]
                if all(any(remainder(f, list(c)+[1], p)) for k in range(1, e//2+1)
                       for c in product(range(p), repeat=k)):
                    self.mod = f
                    break
            else:
                raise ArithmeticError('No field modulus found')
        reps = [digits(n,p,e) for n in range(self.q)]
        self.add = [[encode([(x+y)%p for x,y in zip(a,b)],p) for b in reps] for a in reps]
        self.mul = []
        for a in reps:
            row=[]
            for b in reps:
                f=[0]*(2*e-1)
                for i,x in enumerate(a):
                    for j,y in enumerate(b):
                        f[i+j]=(f[i+j]+x*y)%p
                row.append(encode(remainder(f,self.mod,p),p))
            self.mul.append(row)

    def power(self, x, n):
        result=1
        while n:
            if n%2:
                result=self.mul[result][x]
            x=self.mul[x][x]
            n//=2
        return result

    def eval(self, coeffs, x):
        value=0
        for c in reversed(coeffs):
            value=self.add[self.mul[value][x]][c]
        return value

    def embedding(self, small):
        if self.p != small.p or self.e % small.e:
            raise ValueError('Incompatible fields')
        root=next(x for x in range(self.q) if self.eval(small.mod,x)==0)
        return [self.eval(digits(i,small.p,small.e),root) for i in range(small.q)]


@cache
def field(p, e):
    return Field(p,e)


@cache
def terms(d):
    return tuple((i,j) for i in range(d,-1,-1) for j in range(d-i,-1,-1))


@cache
def multiplication_indices(d, e):
    out={m:i for i,m in enumerate(terms(d+e))}
    return [[out[x+u,y+v] for u,v in terms(e)] for x,y in terms(d)]


def polys(K, d):
    width=len(terms(d))
    for i in range(width):
        prefix=(0,)*i+(1,)
        for tail in product(range(K.q),repeat=width-1-i):
            yield prefix+tail


def multiply(K, d, a, e, b):
    slots=multiplication_indices(d,e)
    out=[0]*len(terms(d+e))
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    k=slots[i][j]
                    out[k]=K.add[out[k]][K.mul[x][y]]
    return tuple(out)


def norm_forms(K, d):
    result=set()
    for e in divisors(d):
        if e<2 or len(divisors(e))!=2:
            continue
        L=field(K.p,K.e*e)
        back={y:x for x,y in enumerate(L.embedding(K))}
        frob=[L.power(i,K.q) for i in range(L.q)]
        for f in polys(L,d//e):
            value,conj=(1,),f
            for j in range(e):
                value=multiply(L,(d//e)*j,value,d//e,conj)
                conj=tuple(frob[x] for x in conj)
            assert conj==f
            result.add(tuple(back[x] for x in value))
    return result



@cache
def binary_weights(K, h):
    """Factor a binary restriction by monic division, handling the root at infinity."""
    if not any(h):
        return None
    coeff = list(h)
    infinity = 0
    while not coeff[-1]:
        coeff.pop()
        infinity += 1
    if infinity > 1:
        return None
    inv = K.power(coeff[-1], K.q-2)
    coeff = [K.mul[x][inv] for x in coeff]
    neg = [next(y for y in range(K.q) if K.add[x][y] == 0) for x in range(K.q)]
    weights = [1]*infinity
    for k in range(1, len(coeff)):
        for low in product(range(K.q), repeat=k):
            if len(coeff) <= k:
                break
            divisor = low+(1,)
            multiplicity = 0
            while len(coeff)>k:
                rem = list(coeff)
                quotient = [0]*(len(coeff)-k)
                for j in range(len(quotient)-1,-1,-1):
                    c = rem[j+k]
                    quotient[j] = c
                    for i,v in enumerate(divisor):
                        rem[i+j] = K.add[rem[i+j]][neg[K.mul[c][v]]]
                if any(rem):
                    break
                multiplicity += 1
                if multiplicity > 1:
                    return None
                coeff = quotient
            if multiplicity:
                weights.append(k)
    assert coeff == [1]
    return tuple(sorted(weights))


def field_check(K, d):
    reducible=set()
    for i in range(1,d//2+1):
        for a in polys(K,i):
            for b in polys(K,d-i):
                reducible.add(multiply(K,i,a,d-i,b))
    norms=norm_forms(K,d)
    width=1<<(K.q+1)
    bucket=[[0]*width for _ in range(3)]
    restriction=[terms(d).index((i,d-i)) for i in range(d+1)]
    squarefree_buckets={}
    for f in polys(K,d):
        h=[f[i] for i in restriction]
        if any(h):
            normalizer=K.power(next(c for c in reversed(h) if c),K.q-2)
            binary=tuple(K.mul[normalizer][c] for c in h)
            weights=binary_weights(K,binary)
            if weights:
                row=squarefree_buckets.setdefault(binary,[0,0,0])
                row[0]+=1
                row[1]+=f not in reducible
                row[2]+=f not in reducible and f not in norms
        mask=sum((K.eval(h,u)==0)<<u for u in range(K.q)) + ((h[-1]==0)<<K.q)
        bucket[0][mask]+=1
        if f not in reducible:
            bucket[1][mask]+=1
            if f not in norms:
                bucket[2][mask]+=1
    for binary,row in squarefree_buckets.items():
        weights=binary_weights(K,binary)
        assert tuple(row)==(K.q**comb(d+1,2),*squarefree_counts(K.q,weights)),(K.q,binary,weights,row)
    for row in bucket:
        for i in range(K.q+1):
            for mask in range(width):
                if not mask>>i & 1:
                    row[mask]+=row[mask|1<<i]
    for mask in range(width):
        n=mask.bit_count()
        assert tuple(row[mask] for row in bucket)==counts(K.q,d,n),(K.q,d,mask)
        if n==d:
            assert bucket[2][mask]==split_intersection(K.q,d)+(d==1)
    return bucket[0][0],width,len(squarefree_buckets)


def graph_check(n):
    edges=list(combinations(range(n),2))
    tally=Counter()
    for mask in range(1<<len(edges)):
        vertices={0}
        while True:
            expanded=set(vertices)
            for k,(a,b) in enumerate(edges):
                if mask>>k & 1 and (a in vertices or b in vertices):
                    expanded.update((a,b))
            if expanded==vertices:
                break
            vertices=expanded
        if len(vertices)==n:
            tally[mask.bit_count()]+=1
    for q in (2,3,4,5,7,9):
        c=sum(num*(q-1)**m for m,num in tally.items());assert c==connected(q,n)
        lo,hi=cut_bounds(q,n)
        assert lo <= 1-Fraction(c,q**len(edges)) <= hi


if __name__=='__main__':
    total=pointsets=restrictions=0
    for p,e,maximum in ((2,1,4),(3,1,3),(2,2,3),(5,1,2)):
        for d in range(1,maximum+1):
            n,s,b=field_check(field(p,e),d)
            total+=n;pointsets+=s;restrictions+=b
            print('field',p**e,'degree',d,'projective forms',n,'point sets',s,'squarefree tops',b,flush=True)
    for n in range(1,7):graph_check(n)
    print('Verified',total,'projective forms;',pointsets,'labeled point-set cases;',restrictions,'squarefree top forms; 6 graph orders.')
