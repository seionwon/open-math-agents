"""Build or use a modulo 2^32 certificate for T_grid(4u-1,4v-1).

The build inputs are four-column CSVs (side,i,j,value), without headers,
from grid_points --residues SIDE 32 THREADS. Evaluation accepts signed x,y.
"""
import argparse
import csv
from math import comb
from pathlib import Path

MODULUS=1 << 32

def weight(i):
    return 3*i-i.bit_count()

def indices():
    return [(i,j) for i in range(16) for j in range(16) if weight(i)+weight(j)<32]

def binomial(z,k):
    return comb(z,k) if z>=0 else (-1)**k*comb(k-1-z,k)

def value(coefs,x,y):
    if (x+1)%4 or (y+1)%4:
        raise ValueError("both arguments must be 3 modulo 4")
    u,v=(x+1)//4,(y+1)//4
    return sum(c*binomial(u,i)*binomial(v,j) for (i,j),c in coefs.items())%MODULUS

def make(nodes):
    domain=indices()
    assert set(nodes)==set(domain) and len(domain)==80
    result={}
    for i,j in domain:
        c=sum((-1)**(i-a+j-b)*comb(i,a)*comb(j,b)*nodes[a,b]
              for a in range(i+1) for b in range(j+1)) % MODULUS
        assert c%(1<<(weight(i)+weight(j)))==0
        result[i,j]=c
    assert all(value(result,4*i-1,4*j-1)==v for (i,j),v in nodes.items())
    return result

def read_certificate(path):
    out={}
    with path.open() as f:
        for row in csv.DictReader(f):
            n,i,j,c=(int(row[column]) for column in ('side','u_order','v_order','coefficient_mod_2_32'))
            assert (i,j) not in out.setdefault(n,{})
            out[n][i,j]=c
    return out

def signed_polynomial(path, coefs):
    with path.open() as f:
        terms=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
    def finish(x,y):
        return sum(c*pow(x,i,MODULUS)*pow(y,j,MODULUS) for i,j,c in terms)%MODULUS
    for i,j in indices():
        x,y=4*i-1,4*j-1
        assert value(coefs,x,y)==finish(x,y)
    for x,y in [(-17,27),(3,-29),(-21,-9),(39,19),(103,-65),(-1001,2003)]:
        assert value(coefs,x,y)==finish(x,y)

def build(directory, dest):
    nchecks=0
    with dest.open('w') as f:
        f.write('side,u_order,v_order,coefficient_mod_2_32\n')
        for n in range(1,17):
            with (directory/f'grid-residue-{n}.csv').open() as g:
                rows=[tuple(map(int,row)) for row in csv.reader(g)]
            assert len(rows)==80 and all(side==n and 0<=v<MODULUS for side,i,j,v in rows)
            c=make({(i,j):v for _,i,j,v in rows})
            assert c[0,0]==(-2)**(n-1)%MODULUS
            assert all(v%(1<<n)==0 for k,v in c.items() if k!=(0,0))
            for (i,j),v in c.items():
                f.write(f'{n},{i},{j},{v}\n')
            table=directory/f'tutte-{n}.csv'
            if table.exists():
                signed_polynomial(table,c)
            for path in directory.glob(f'grid-point-{n}-*.csv'):
                side,height,x,y,z=map(int,path.read_text().split(','))
                assert side==height==n and value(c,x,y)==z%MODULUS
                nchecks+=1
    print(f'Checked 16 grids, 1280 Newton coefficients, all valuation identities and {nchecks} exact specializations.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    action=p.add_subparsers(dest='cmd',required=True)
    b=action.add_parser('build'); b.add_argument('directory',type=Path); b.add_argument('output',type=Path)
    e=action.add_parser('eval'); e.add_argument('certificate',type=Path); e.add_argument('side',type=int)
    e.add_argument('x',type=int); e.add_argument('y',type=int)
    a=p.parse_args()
    if a.cmd=='build': build(a.directory,a.output)
    else: print(value(read_certificate(a.certificate)[a.side],a.x,a.y))
