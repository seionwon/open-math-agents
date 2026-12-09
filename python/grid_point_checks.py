"""Independent one- and two-state Potts congruences for an exact grid evaluation table."""
import argparse
import csv
from functools import cache
from pathlib import Path
from grid_coefficients import ising

def verify(path):
    get_ising=cache(ising)
    with path.open() as f: rows=[tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    two=0
    for n,x,y,t in rows:
        v=n*n;e=2*n*(n-1);w=y-1;q=(x-1)*w
        # FK identity Z(q,w)=q*w^(V-1)*T(1+q/w,1+w).
        # Reduce the polynomial Z in q at 1 and 2, independently of connectivity transfer.
        m=abs(q-1)
        assert (q*pow(w,v-1,m)*t-pow(y,e,m))%m==0
        m=abs(q-2)//2
        if m>1:
            assert (q*pow(w,v-1,m)*t-get_ising(n,y))%m==0
            two+=1
    print(f'{len(rows)} one-state and {two} two-state congruences verified.')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('table',type=Path)
    verify(p.parse_args().table)
