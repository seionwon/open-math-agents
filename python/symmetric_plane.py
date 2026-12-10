"""Uniform symmetric plane partitions in a by a by c boxes, including binary-encoded heights."""
from argparse import ArgumentParser
from itertools import combinations
import json
from math import comb, factorial, prod
from secrets import randbelow

def exact_quotient(n, d):
    q, r = divmod(n,d)
    if r:
        raise ArithmeticError("nonintegral elimination or counting step")
    return q

def determinant(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    a = [row[:] for row in matrix]
    sign, previous = 1, 1
    for k in range(n-1):
        if not a[k][k]:
            j = next((j for j in range(k+1,n) if a[j][k]), None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j] = exact_quotient(pivot*a[i][j]-a[i][k]*a[k][j],previous)
        previous = pivot
    return sign*a[-1][-1]

def pfaffian(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    if n % 2:
        raise ValueError("the skew matrix must have even order")
    a = [row[:] for row in matrix]
    previous,sign = 1,1
    for k in range(0,n-1,2):
        if not a[k][k+1]:
            j = next((j for j in range(k+2,n) if a[k][j]),None)
            if j is None:
                return 0
            a[k+1],a[j] = a[j],a[k+1]
            for row in a:
                row[k+1],row[j] = row[j],row[k+1]
            sign = -sign
        pivot = a[k][k+1]
        for i in range(k+2,n):
            for j in range(i+1,n):
                value = exact_quotient(pivot*a[i][j] - a[k][i]*a[k+1][j]
                                       + a[k][j]*a[k+1][i],previous)
                a[i][j],a[j][i] = value,-value
        previous = pivot
    return sign*previous

def vandermonde(row):
    return prod(y-x for x,y in combinations(row,2))

def box_count(a,c):
    """Independent closed cardinality, used for checking the sampler."""
    if min(a,c)<0:
        raise ValueError("negative box dimension")
    den = [i+j+1 for i in range(a) for j in range(i,a)]
    return exact_quotient(prod(c+d for d in den),prod(den))

def top_tail(a,c,prefix,lower):
    """Number with this top prefix and every remaining particle at least lower."""
    r = a-len(prefix)
    denominator = prod(factorial(j) for j in range(a))
    fixed = vandermonde(prefix)
    if not r:
        return exact_quotient(fixed,denominator)
    length = a+c-lower
    if length < r:
        return 0
    order = r+r%2
    moments = [[0]*order for _ in range(order)]
    answer = [[0]*order for _ in range(order)]
    sums = [0]*r
    degree = 2*a
    limit = min(degree,length)
    for t in range(1,limit+1):
        x = t-1
        row = [prod(lower+x-h for h in prefix)]
        for j in range(1,r):
            row.append(row[-1]*x)
        for i in range(r):
            for j in range(i+1,r):
                moments[i][j] += sums[i]*row[j]-sums[j]*row[i]
            sums[i] += row[i]
            if r%2:
                moments[i][r] = sums[i]
        if length > limit:
            weight = (-1)**(degree-t)*comb(length,t)*comb(length-t-1,degree-t)
            for i in range(order):
                for j in range(i+1,order):
                    answer[i][j] += weight*moments[i][j]
    if length == limit:
        answer = moments
    for i in range(order):
        for j in range(i+1,order):
            answer[j][i] = -answer[i][j]
    return exact_quotient(fixed*pfaffian(answer),denominator)

def row_count(intervals):
    """Completion count for a lower interlacing row with independent interval restrictions."""
    if any(lo>hi for lo,hi in intervals):
        return 0
    return determinant([[comb(hi+1,j+1)-comb(lo,j+1) for j in range(len(intervals))]
                        for lo,hi in intervals])

def to_matrix(rows):
    n = len(rows)
    out = [[0]*n for _ in range(n)]
    for d,row in enumerate(rows):
        for i in range(n-d):
            j = len(row)-1-i
            out[i][i+d] = out[i+d][i] = row[j]-j
    return out

def from_matrix(matrix,c):
    a = len(matrix)
    if any(len(row)!=a for row in matrix):
        raise ValueError("matrix is not square")
    for i in range(a):
        for j in range(a):
            x = matrix[i][j]
            if (type(x) is not int or not 0<=x<=c or x!=matrix[j][i] or
                    (i and x>matrix[i-1][j]) or (j and x>matrix[i][j-1])):
                raise ValueError("matrix is not a symmetric plane partition in this box")
    return [[matrix[a-d-1-j][a-1-j]+j for j in range(a-d)] for d in range(a)]

def traverse(a,c,index=None,matrix=None):
    if min(a,c)<0:
        raise ValueError("negative box dimension")
    given = from_matrix(matrix,c) if matrix is not None else None
    mass = top_tail(a,c,(),0)
    if given is None and (type(index) is not int or not 0<=index<mass):
        raise ValueError("rank outside the box")
    skipped = 0
    def choose(lo,hi,cumulative,d,j):
        nonlocal index,mass,skipped
        if given is None:
            left,right = lo,hi
            while left<right:
                middle = (left+right)//2
                if index<cumulative(middle):
                    right = middle
                else:
                    left = middle+1
            choice = left
        else:
            choice = given[d][j]
            if not lo<=choice<=hi:
                raise ValueError("slice does not interlace")
        less = 0 if choice==lo else cumulative(choice-1)
        through = mass if choice==hi else cumulative(choice)
        if not 0<=less<through<=mass:
            raise ArithmeticError("invalid conditional count")
        if given is None:
            index -= less
        skipped += less
        mass = through-less
        return choice

    top = []
    for k in range(a):
        lo = top[-1]+1 if top else 0
        hi = c+k
        base = mass
        def cumulative(t):
            return base-top_tail(a,c,top,t+1)
        top.append(choose(lo,hi,cumulative,0,k))
    rows = [top] if a else []
    while rows and len(rows[-1])>1:
        upper = rows[-1]
        intervals = [(x,y-1) for x,y in zip(upper,upper[1:])]
        row = []
        for j in range(len(intervals)):
            lo,hi = intervals[j]
            def cumulative(t):
                return row_count(intervals[:j]+[(lo,t)]+intervals[j+1:])
            chosen = choose(lo,hi,cumulative,len(rows),j)
            row.append(chosen)
            intervals[j] = (chosen,chosen)
        rows.append(row)
    if mass!=1 or (given is None and index!=0):
        raise ArithmeticError("rank did not end in a singleton")
    return to_matrix(rows) if given is None else skipped

def unrank(a,c,index):
    return traverse(a,c,index=index)

def rank(matrix,c):
    return traverse(len(matrix),c,matrix=matrix)

def sample(a,c,random_below=randbelow):
    if min(a,c)<0:
        raise ValueError("negative box dimension")
    return unrank(a,c,random_below(top_tail(a,c,(),0)))

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    subs=parser.add_subparsers(dest='command',required=True)
    for name in ('count','sample','unrank'):
        cmd=subs.add_parser(name)
        cmd.add_argument('side',type=int)
        cmd.add_argument('height',type=int)
        if name=='unrank':
            cmd.add_argument('index',type=int)
    cmd=subs.add_parser('rank')
    cmd.add_argument('height',type=int)
    cmd.add_argument('matrix',type=json.loads)
    args=parser.parse_args()
    if args.command=='rank':
        print(rank(args.matrix,args.height))
    elif args.command=='count':
        print(top_tail(args.side,args.height,(),0))
    else:
        result = unrank(args.side,args.height,args.index) if args.command=='unrank' else sample(args.side,args.height)
        print(json.dumps(result))
