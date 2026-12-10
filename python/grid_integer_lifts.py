"""Recover individual integer Tutte coefficients from residues and exact row/column totals."""
import argparse
import csv
from pathlib import Path
from grid_triangular_decode import max_cycles
from grid_modular_verify import load_grid,rows

def coefficients(n,folder,axis):
    name='forests' if axis=='x' else 'connected'
    one=folder/f'grid-{n}-{name}.csv'
    if not one.is_file():one=folder/f'grid-{n}-{axis}-fixed-1.csv'
    zero=folder/f'grid-{n}-{axis}-fixed-0.csv'
    def col(path):
        r=rows(path)
        assert [int(v['degree']) for v in r]==list(range(len(r)))
        return [int(v['tutte_coefficient']) for v in r]
    return col(one),col(zero)

def bounds(n,folder,bits,path,reference=None):
    mod=1<<bits
    a=[[v%mod for v in row] for row in load_grid(n,folder)]
    row_total,row_edge=coefficients(n,folder,'x')
    col_total,col_edge=coefficients(n,folder,'y')
    assert len(row_total)==len(a) and len(col_total)==len(a[0]) and row_edge[0]==col_edge[0]
    for i,z in enumerate(row_edge):
        assert a[i][0]==z%mod;a[i][0]=z
    for j,z in enumerate(col_edge):
        assert a[0][j]==z%mod;a[0][j]=z
    rank=n*n-1
    last=[max_cycles(rank-i) for i in range(len(a))]
    assert all(not any(row[last[i]+1:]) for i,row in enumerate(a))
    def lifts(target,base):
        z=target-sum(base)
        if z<0 or z%mod:raise ArithmeticError("incompatible marginal")
        return z//mod
    R=[lifts(t,row) for t,row in zip(row_total,a)]
    C=[lifts(t,col) for t,col in zip(col_total,zip(*a))]
    assert R[0]==C[0]==0 and sum(R)==sum(C)
    demand=[0]*len(C)
    for k,r in zip(last,R):demand[k]+=r
    cumulative=[0]*len(C);forced=[0]*len(C)
    for j in range(len(C)):
        cumulative[j]=C[j]+(cumulative[j-1] if j else 0)
        forced[j]=demand[j]+(forced[j-1] if j else 0)
    slack=[x-y for x,y in zip(cumulative,forced)]
    assert min(slack)>=0 and slack[-1]==0
    exact=count=positive=new_positive=0
    expected={}
    if reference:
        expected={(int(x['x_degree']),int(x['y_degree'])):int(x['coefficient']) for x in rows(reference)}
    with path.open('w',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(('x_degree','y_degree','least_possible_integer','greatest_possible_integer'))
        for i,row in enumerate(a):
            k=last[i];cap=R[i]
            for j in range(k,-1,-1):
                if i==0 or j==0:lo=hi=row[j]
                else:
                    if j<k:cap=min(cap,slack[j])
                    u=min(cap,C[j])
                    l=max(0,R[i]+forced[j-1]+C[j]-cumulative[k])
                    if l>u:raise ArithmeticError("infeasible coefficient interval")
                    lo,hi=row[j]+mod*l,row[j]+mod*u
                if reference:
                    actual=expected.get((i,j),0);assert lo<=actual<=hi and (actual-lo)%mod==0
                writer.writerow((i,j,lo,hi));count+=1
                if lo==hi:
                    exact+=1;positive+=int(lo>0);new_positive+=int(lo>0 and i*j!=0)
    print('side',n,'bits',bits,'candidate degrees',count,'exact',exact,'positive exact',positive,
          'positive exact away from axes',new_positive,'known zero outside candidate degrees',len(a)*len(C)-count,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('n',type=int);p.add_argument('folder',type=Path);p.add_argument('csv',type=Path)
    p.add_argument('--bits',type=int,default=32,choices=range(1,33));p.add_argument('--reference',type=Path)
    v=p.parse_args();bounds(v.n,v.folder,v.bits,v.csv,v.reference)
