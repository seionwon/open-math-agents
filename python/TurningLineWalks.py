"""Exact extremal turning walks, MathOverflow 312375.

python-flint implements exact rational matrix inversion. Optional z3-solver
checks whether specified crossing orders are realizable by real straight lines.
A search over every simple wiring diagram also bounds all straight-line
arrangements. A realizable optimum certifies equality in the straight-line class.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from flint import fmpq, fmpq_mat


def diagrams(n):
    """Lexicographically first reduced word in each commutation class."""
    order = list(range(n))
    word = []
    length = comb(n, 2)
    def visit():
        if len(word) == length:
            yield tuple(word)
            return
        for j in range(n-1):
            if order[j] > order[j+1]:
                continue
            # A commuting larger letter immediately before the movable suffix
            # would put this word after another representative of its class.
            for earlier in reversed(word):
                if abs(earlier-j) <= 1:
                    break
                if earlier > j:
                    break
            else:
                earlier = j
            if earlier > j+1:
                continue
            order[j],order[j+1] = order[j+1],order[j]
            word.append(j)
            yield from visit()
            word.pop()
            order[j],order[j+1] = order[j+1],order[j]
    yield from visit()


def crossing_orders(n, word):
    order, rows = list(range(n)), [[] for _ in range(n)]
    for j in word:
        i,k = order[j],order[j+1]
        assert i < k
        rows[i].append(k)
        rows[k].append(i)
        order[j],order[j+1] = k,i
    assert order == list(reversed(range(n)))
    return rows


def from_lines(slopes, intercepts):
    n=len(slopes)
    assert all(slopes[i] > slopes[i+1] for i in range(n-1))
    rows=[]
    for i in range(n):
        values=[(Fraction(intercepts[j]-intercepts[i],slopes[i]-slopes[j]), j) for j in range(n) if i!=j]
        assert len({x for x,j in values})==n-1
        rows.append([j for x,j in sorted(values)])
    return rows


def analyze(rows):
    n=len(rows)
    states=[(i,j) for i in range(n) for j in range(n) if i!=j]
    ix={s:k for k,s in enumerate(states)}
    size=len(states)
    a=fmpq_mat(size,size)
    col_degree=[0]*size
    for i, row in enumerate(rows):
        assert sorted(row)==[j for j in range(n) if i!=j]
        for k,j in enumerate(row):
            s=ix[i,j]
            a[s,s]=2
            for z in (k-1,k+1):
                if 0<=z<len(row):
                    nxt=ix[row[z],i]
                    a[s,nxt]-=1
                    col_degree[nxt]+=1
    f=2*a.inv()
    one=fmpq_mat([[1] for s in states])
    exits=f*one
    # Entrance distribution is proportional to the incoming probability deficit.
    deficit=fmpq_mat([[fmpq(2-v,2) for v in col_degree]])
    assert deficit*f==fmpq_mat([[1]*size])
    assert (deficit*exits)[0,0]==n*(n-1)
    hit,ex={},{}
    for i,j in combinations(range(n),2):
        x,y=ix[i,j],ix[j,i]
        u,v,w,z=f[x,x],f[x,y],f[y,x],f[y,y]
        assert u==z and u*z>v*w
        # Inverse of the two-state fundamental submatrix equals I-firstReturn.
        hit[i,j]=1-(u+z-v-w)/(2*(u*z-v*w))
        ex[i,j]=(exits[x,0]+exits[y,0])/2
    average=sum(ex.values())/len(ex)
    # Independently evaluate the second moment of the entrance excursion.
    second=2*f*exits-exits
    variance=(deficit*second)[0,0]/n-(n-1)**2
    assert variance==2*(n-1)*average-n*(n-1)
    return {'greatest_return':max(hit.values()),'worst_exit':max(ex.values()),
            'average_exit':average,'average_return':sum(hit.values())/len(hit),'entrance_variance':variance}


def real_witness(rows):
    """Complete QF_NRA feasibility test. Only return independently checked rational witnesses."""
    import z3
    n=len(rows)
    if n==2:
        return [1,0],[0,0]
    m,b=[z3.Real(f'm{i}') for i in range(n)],[z3.Real(f'b{i}') for i in range(n)]
    slv=z3.SolverFor('QF_NRA')
    slv.add(m[0]==1,m[-1]==0,b[0]==0,b[-1]==0)
    for i in range(n-1):
        slv.add(m[i]>m[i+1])
    for i, row in enumerate(rows):
        for j,k in zip(row,row[1:]):
            det=(b[k]-b[i])*(m[i]-m[j])-(b[j]-b[i])*(m[i]-m[k])
            slv.add(det>0 if ((i<j)==(i<k)) else det<0)
    check=slv.check()
    if check==z3.unsat:
        return None
    if check!=z3.sat:
        raise RuntimeError(slv.reason_unknown())
    model=slv.model()
    def approx(v, places):
        x=model.eval(v,model_completion=True)
        if isinstance(x,z3.AlgebraicNumRef):
            x=x.approx(places)
        return Fraction(x.numerator_as_long(),x.denominator_as_long())
    for k in (8,16,32,64,128,256,512):
        slopes=[approx(x,k) for x in m]
        intercepts=[approx(x,k) for x in b]
        try:
            if from_lines(slopes,intercepts)==rows:
                return slopes,intercepts
        except (AssertionError,ZeroDivisionError):
            continue
    raise ArithmeticError('Open feasible cell needs more rational precision')


def census(n, certify=False):
    if n<2:
        raise ValueError("At least two lines are required.")
    best={}
    count=0
    for word in diagrams(n):
        count+=1
        result=analyze(crossing_orders(n,word))
        for metric,value in result.items():
            for direction in ('min','max'):
                key=metric+'_'+direction
                if key not in best or (value<best[key][0] if direction=='min' else value>best[key][0]):
                    best[key]=[value,word,1]
                elif value==best[key][0]:
                    best[key][2]+=1
    witnesses={}
    if certify:
        for value,word,ties in best.values():
            if word in witnesses:
                continue
            w=real_witness(crossing_orders(n,word))
            if w is None:
                raise ArithmeticError('Extremal wiring needs a different realizable representative.')
            witnesses[word]=[[str(v) for v in row] for row in w]
    return {'n':n,'wiring_classes':count,'extrema':{
        key:{'value':str(value),'word':word,'ties':ties,
             **({'lines':witnesses[word]} if certify else {})} for key,(value,word,ties) in best.items()}}


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('--certify',action='store_true')
    options=parser.parse_args()
    print(json.dumps(census(options.n,options.certify),indent=2))
