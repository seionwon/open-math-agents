"""Tighten integer grid Tutte coefficient intervals using exact binomial activities.

Each connected graph satisfies z^rank*T(1+1/z,1+z)=(1+z)^edges.
We add all coefficient equations, exact marginals and available evaluation
equations. For the edge layers, subtract row or column minima from each
linear functional to incorporate the known marginals before updating boxes.
"""
import argparse
import csv
from math import comb
from pathlib import Path
from grid_integer_lifts import coefficients
from grid_modular_verify import rows


def refine(n, folder, input_path, output_path, bits, points=None, reference=None):
    step=1<<bits
    rank=n*n-1
    edges=2*n*(n-1)
    A=rows(input_path)
    ij=[(int(v['x_degree']),int(v['y_degree'])) for v in A]
    low=[int(v['least_possible_integer']) for v in A]
    high=[int(v['greatest_possible_integer']) for v in A]
    start=sum(a==b for a,b in zip(low,high))
    true={}
    if reference:
        true={(int(v['x_degree']),int(v['y_degree'])):int(v['coefficient']) for v in rows(reference)}
    row_totals,_=coefficients(n,folder,'x')
    col_totals,_=coefficients(n,folder,'y')
    byrow=[[] for _ in row_totals]
    bycol=[[] for _ in col_totals]
    for q,(i,j) in enumerate(ij):
        byrow[i].append(q)
        bycol[j].append(q)
    choose=[[comb(s,d) for d in range(s+1)] for s in range(rank+1)]
    constraints=[]

    def add(target, terms):
        residual=target-sum(low[q]*c for q,c in terms)
        if residual%step:raise ArithmeticError('incompatible equation')
        live=[(q,c) for q,c in terms if c and low[q]!=high[q]]
        if live:constraints.append((residual//step,live))
        elif residual:raise ArithmeticError('fixed equation failed')

    for ids,target in zip(byrow+bycol,row_totals+col_totals):
        add(target,[(q,1) for q in ids])
    for k in range(edges+1):
        data=[]
        for i,j in ij:
            d=k-rank+i
            data.append(choose[i+j][d] if 0<=d<=i+j else 0)
        target=comb(edges,k)
        add(target,[(q,c) for q,c in enumerate(data) if c])
        # On each marginal, coefficients on fixed cells can be subtracted
        # in the constant. Subtracting the minimum among live cells leaves
        # a nonnegative functional on the remaining unknowns.
        for groups,totals in [(byrow,row_totals),(bycol,col_totals)]:
            out=[]
            adjusted=target
            for ids,total in zip(groups,totals):
                floor=min((data[q] for q in ids if low[q]!=high[q]),default=0)
                adjusted-=floor*total
                out.extend((q,data[q]-floor) for q in ids if data[q]!=floor)
            add(adjusted,out)
    if points:
        for v in rows(points):
            if int(v['side'])!=n:continue
            x,y,target=(int(v[key]) for key in ('x','y','tutte_value'))
            xp=[x**i for i in range(len(byrow))]
            yp=[y**j for j in range(len(bycol))]
            add(target,[(q,xp[i]*yp[j]) for q,(i,j) in enumerate(ij)])
    L=[0]*len(ij)
    H=[(b-a)//step for a,b in zip(low,high)]
    for iteration in range(60):
        tightened=0
        for target,terms in constraints:
            lo=hi=0
            for q,c in terms:
                a,b=L[q],H[q]
                if c<0:a,b=b,a
                lo+=a*c
                hi+=b*c
            if not lo<=target<=hi:raise ArithmeticError(('infeasible',n,iteration))
            slack_low=target-lo
            slack_high=hi-target
            for q,c in terms:
                a,b=L[q],H[q]
                if c>0:
                    nlo=max(a,b-slack_high//c)
                    nhi=min(b,a+slack_low//c)
                else:
                    w=-c
                    nlo=max(a,b-slack_low//w)
                    nhi=min(b,a+slack_high//w)
                if nlo>nhi:raise ArithmeticError('invalid bounds')
                if (a,b)!=(nlo,nhi):
                    L[q],H[q]=nlo,nhi
                    tightened+=1
        print('round',iteration+1,'improved bounds',tightened,
              'exact',sum(a==b for a,b in zip(L,H)),flush=True)
        if not tightened:break
    with output_path.open('w',newline='') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow(('x_degree','y_degree','least_possible_integer','greatest_possible_integer'))
        for q,(i,j) in enumerate(ij):
            a,b=low[q]+step*L[q],low[q]+step*H[q]
            if reference:
                z=true.get((i,j),0)
                assert a<=z<=b and (z-a)%step==0
            wr.writerow((i,j,a,b))
    print('side',n,'bits',bits,'before',start,'after',sum(a==b for a,b in zip(L,H)),
          'cells improved',sum(a!=0 or h!=(v-u)//step for a,h,u,v in zip(L,H,low,high)),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int)
    p.add_argument('folder',type=Path)
    p.add_argument('intervals',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--bits',type=int,default=32,choices=range(1,33))
    p.add_argument('--points',type=Path)
    p.add_argument('--reference',type=Path)
    v=p.parse_args()
    refine(v.side,v.folder,v.intervals,v.output,v.bits,v.points,v.reference)
