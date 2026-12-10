"""Run either exact certificate method with incremental local cyclotomic arithmetic."""
import argparse
from pathlib import Path
from functools import cache
import sun_cyclotomic as waves
import sun_envelope as envelopes
from sun_local_waves import Factory

def execute(method,first,last,folder,reference=None):
    root=Path(__file__).resolve().parent
    factory=Factory()
    indexed={}
    last_k=0
    def local(k):
        nonlocal last_k
        for j in range(last_k+1,k+1):
            indexed[j]=factory.family(j)
        last_k=max(last_k,k)
        return indexed[k]
    if method=='pair':
        waves.family=local
        run=waves.certify
    else:
        # Enclosures retain the actual bounds, and release the full per-residue wave tables.
        class Local:
            def __call__(self,k):return factory.family(k)
            def cache_clear(self):pass
        envelopes.family=Local()
        for j in range(1,first+1):
            if (root/'quota-stop').exists():return
            envelopes.enclosures(j)
        run=envelopes.certify
    folder.mkdir(exist_ok=True,parents=True)
    for i in range(first,last+1):
        if (root/'quota-stop').exists():return
        run(i,folder)
        if reference and (reference/f'degree-{i}.json').exists():
            assert (reference/f'degree-{i}.json').read_bytes()==(folder/f'degree-{i}.json').read_bytes()

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('method',choices=['pair','envelope'])
    p.add_argument('first',type=int);p.add_argument('last',type=int);p.add_argument('folder',type=Path)
    p.add_argument('--compare',type=Path)
    a=p.parse_args();execute(a.method,a.first,a.last,a.folder,a.compare)
