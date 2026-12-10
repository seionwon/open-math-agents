"""Audit and compact the rational lower polynomials from the partition-wave envelope."""
import argparse
import bz2
import csv
import json
from pathlib import Path
from flint import fmpq, fmpq_poly as Poly
from sun_cyclotomic import direct_counts

def package(first,last,source,stem):
    records=[]
    thresholds=[]
    for i in range(first,last+1):
        data=json.loads((source/f'degree-{i}.json').read_text())
        assert data['degree']==i
        p=Poly([fmpq(x) for x in data['lower']])
        n=data['tail_from']
        assert all(x>=0 for x in p(Poly([n,1])))
        if n>1:
            assert any(x<0 for x in p(Poly([n-1,1])))
        m=data['direct_through']
        assert m>=n-1 and m>=1
        values=direct_counts(i,m)
        assert min(values)==data['minimum_direct']>=0 and str(values[-1])==data['direct_last']
        assert all(p(j)<=v for j,v in enumerate(values,1))
        records.append(data)
        thresholds.append((i,n,m,min(values)))
    with stem.with_suffix('.json.bz2').open('wb') as raw:
        with bz2.BZ2File(raw,'wb',compresslevel=6) as packed:
            packed.write(b'[')
            for index,row in enumerate(records):
                if index:packed.write(b',')
                packed.write(json.dumps(row,separators=(',',':')).encode())
            packed.write(b']\n')
    with stem.with_suffix('.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('degree','nonnegative_tail_from_n','direct_check_through_n','minimum_direct'))
        out.writerows(thresholds)
    print(first,last,'largest tail',max(x[1] for x in thresholds),'compressed bytes',stem.with_suffix('.json.bz2').stat().st_size,flush=True)

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('first',type=int);arg.add_argument('last',type=int)
    arg.add_argument('source',type=Path);arg.add_argument('stem',type=Path)
    a=arg.parse_args();package(a.first,a.last,a.source,a.stem)
