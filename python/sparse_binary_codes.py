"""Exact fixed-coordinate recovery times from binary linear codes up to permutation."""
import argparse
from collections import Counter,defaultdict
import csv
from fractions import Fraction
from functools import lru_cache
from math import comb,prod
from pathlib import Path
import json,time
import pynauty


def words(rows):
    result=[0]
    for r in rows:result.extend([x^r for x in result])
    return result


def reduce_basis(vectors):
    reduced={}
    for x in vectors:
        while x:
            p=x.bit_length()-1
            if p not in reduced:
                reduced[p]=x
                break
            x^=reduced[p]
    return tuple(reduced[p] for p in sorted(reduced,reverse=True))


def dual(n,rows):
    columns=list(rows)
    pivots=[]
    for i in range(n):
        h=next((j for j in range(len(pivots),len(columns)) if columns[j]>>i&1),None)
        if h is None:continue
        r=len(pivots)
        columns[r],columns[h]=columns[h],columns[r]
        for j in range(len(columns)):
            if j!=r and columns[j]>>i&1:columns[j]^=columns[r]
        pivots.append(i)
    assert len(pivots)==len(rows)
    return tuple((1<<i)|sum(((a>>i)&1)<<j for a,j in zip(columns,pivots))
                 for i in range(n) if i not in pivots)


@lru_cache(None)
def bits(mask):
    return tuple(i for i in range(mask.bit_length()) if mask>>i&1)


def canonical(n,rows):
    # A permutation preserves each weight layer. The chosen complete layers
    # span the code, so their colored incidence graph has exactly the wanted
    # equivalence relation, including isolated coordinate positions.
    if not rows:return b'zero'
    group=defaultdict(list)
    for v in words(rows)[1:]:group[v.bit_count()].append(v)
    selected=[]
    base=()
    for weight in sorted(group,key=lambda w:(len(group[w]),w)):
        extension=reduce_basis((*base,*group[weight]))
        if len(extension)==len(base):continue
        selected.extend(group[weight]);base=extension
        if len(base)==len(rows):break
    assert len(base)==len(rows)
    neighbors={n+i:list(bits(v)) for i,v in enumerate(selected)}
    total=n+len(selected)
    graph=pynauty.Graph(total,adjacency_dict=neighbors,
                        vertex_coloring=[set(range(n)),set(range(n,total))])
    return pynauty.certificate(graph)


def gaussian_binomial(n,r):
    return prod(2**n-2**j for j in range(r))//prod(2**r-2**j for j in range(r))


def read_catalog(path):
    return {int(r):[(tuple(rows),count) for rows,count in items]
            for r,items in json.loads(path.read_text()).items()}


def classify(n,previous,stopfile):
    result={}
    def add(new,rows,count):
        key=canonical(n,rows)
        if key in new:new[key][1]+=count
        else:new[key]=[rows,count]
    for r in range(n//2+1):
        new={}
        if r<= (n-1)//2:parents=previous[r]
        else:parents=[(dual(n-1,rows),m) for rows,m in previous[n-1-r]]
        for index,(rows,m) in enumerate(parents):
            # Graph extensions of a code by every possible new coordinate.
            for f in range(1<<r):
                ext=tuple(row|(((f>>i)&1)<<(n-1)) for i,row in enumerate(rows))
                add(new,ext,m)
            if index%32==0 and stopfile.exists():raise InterruptedError('stopped')
        if r:
            for rows,m in previous[r-1]:
                # The other possibility is that the coordinate unit is in
                # the kernel of the puncturing projection.
                add(new,(*rows,1<<(n-1)),m)
        assert sum(m for _,m in new.values())==gaussian_binomial(n,r)
        result[r]=list(new.values())
        print('length',n,'rank',r,'classes',len(new),'labelled',sum(m for _,m in new.values()),flush=True)
    return result


def calculate(n,classes):
    allcodes={}
    for r,items in classes.items():
        allcodes[r]=items
        if r<n-r:allcodes[n-r]=[(dual(n,rows),m) for rows,m in items]
    contributions=[Counter() for _ in range(n+1)]
    ball=[sum(comb(n,i) for i in range(k+1)) for k in range(n+1)]
    for r,items in allcodes.items():
        assert sum(m for _,m in items)==gaussian_binomial(n,r)
        if r==n:continue
        mob=prod(1-(1<<j) for j in range(1,n-r))
        for rows,m in items:
            h=[0]*(n+1)
            for v in words(rows):h[v.bit_count()]+=1
            assert h[0]==1 and sum(h)==1<<r
            mult=m*(n-h[1])*mob
            a=h[0]
            for k in range(1,n+1):
                a+=h[k]
                if mult:
                    assert a<ball[k]
                    contributions[k][ball[k]-a]+=mult
    out=[]
    for k in range(1,n+1):
        B=ball[k]
        value=sum((Fraction(c,d) for d,c in contributions[k].items()),Fraction(0))*Fraction(B,n)
        harmonic=sum(Fraction(1,i) for i in range(1,n+1))
        assert Fraction(n+1,2)<=value<=n+Fraction(n,k)*harmonic
        if k in (1,2,n-1,n):assert value==Fraction(n*B,B-1)
        out.append(value)
    return out


def direct_small(n,k):
    b=[x for x in range(1<<n) if x.bit_count()<=k]
    @lru_cache(None)
    def wait(U):
        if 1 in U:return Fraction(0)
        children=[]
        for x in b:
            if x not in U:children.append(frozenset(U|{y^x for y in U}))
        return (len(b)+sum((wait(V) for V in children),Fraction(0)))/len(children)
    return wait(frozenset({0}))


def run(max_length,folder):
    folder.mkdir(exist_ok=True)
    stop=Path('quota-stop')
    old={0:[((),1)]}
    rows=[]
    for n in range(1,max_length+1):
        if stop.exists():return
        path=folder/f'classes-{n}.json'
        since=time.monotonic()
        if path.exists():current=read_catalog(path)
        else:
            current=classify(n,old,stop)
            temp=path.with_suffix('.partial')
            temp.write_text(json.dumps(current,separators=(',',':')))
            temp.replace(path)
        values=calculate(n,current)
        if n<=5:assert values==[direct_small(n,k) for k in range(1,n+1)]
        best=min(values);opts=[k for k,v in enumerate(values,1) if v==best]
        for k,v in enumerate(values,1):
            rows.append((n,k,v.numerator,v.denominator,format(float(v),'.14g'),int(k in opts)))
        target=folder/'means.csv';temp=target.with_suffix('.partial')
        with temp.open('w',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(('dimension','sparsity','mean_numerator','mean_denominator','mean_decimal','minimizer'))
            writer.writerows(rows)
        temp.replace(target)
        print('dimension',n,'minimizers',opts,'mean',float(best),'seconds',round(time.monotonic()-since,2),flush=True)
        old=current


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('max_length',type=int);p.add_argument('folder',type=Path)
    a=p.parse_args();run(a.max_length,a.folder)
