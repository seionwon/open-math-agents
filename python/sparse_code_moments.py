"""Independently audit weight spectra of labelled binary subspaces."""
import argparse
from collections import Counter
from math import comb
from pathlib import Path
from sparse_binary_codes import dual, gaussian_binomial, read_catalog, words

def run(n, path):
    classes = read_catalog(path)
    ranks = {r: (r,False) for r in classes}
    ranks.update({n-r: (r,True) for r in classes if r < n-r})
    checked = 0
    # Fixed nonzero vectors and distinct ordered pairs have incidence
    # Gaussian(n-1,r-1) and Gaussian(n-2,r-2), respectively.
    pairs = sorted(set((min(n,i),min(n,j)) for i,j in
                       ((1,1),(1,2),(1,3),(1,n),(2,2),(2,3),(2,n),(3,3),(3,n),(n,n))))
    for r,(source,perp) in sorted(ranks.items()):
        first = [0]*(n+1)
        second = Counter()
        for basis,count in classes[source]:
            if perp: basis = dual(n,basis)
            weights = [0]*(n+1)
            for v in words(basis): weights[v.bit_count()] += 1
            for j,a in enumerate(weights): first[j] += count*a
            for i,j in pairs: second[i,j] += count*weights[i]*(weights[j]-(i==j))
        assert first[0] == gaussian_binomial(n,r)
        one = gaussian_binomial(n-1,r-1) if r>=1 else 0
        two = gaussian_binomial(n-2,r-2) if r>=2 else 0
        assert all(first[j]==comb(n,j)*one for j in range(1,n+1))
        for i,j in pairs:
            assert second[i,j] == comb(n,i)*(comb(n,j)-(i==j))*two
        checked += n+1+len(pairs)
    print('dimension',n,'incidence moment identities checked',checked,flush=True)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path);parser.add_argument('lengths',nargs='+',type=int)
    args=parser.parse_args()
    for n in args.lengths:run(n,args.folder/f'classes-{n}.json')
