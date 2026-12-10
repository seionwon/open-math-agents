"""Reconstruct low component-count layers of the open grid over Z/2^32."""
import argparse
import csv
from math import comb
from pathlib import Path

from grid_modular_decode import MASK, Interpolation, modulus, mul, rem, specs
from grid_triangular_decode import max_cycles, read_sample


def records(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def evaluation(poly, point):
    value = 0
    for x in reversed(poly):
        value = (x + point * value) & MASK
    return value


def reconstruct(n, folder, destination, restrict=None):
    nx, ny, xs, ys = specs(n)
    sub = folder / f'grid-mod32-{n}'
    rank = n*n-1
    nullity = (n-1)**2
    cut = nullity-18
    high = records(folder/'grid-rank-bands'/f'grid-{n}-dual-top-18.csv')
    front = [(int(v['x_degree']), int(v['y_degree']), int(v['coefficient']))
             for v in records(folder/f'grid-{n}-top-boundary.csv')]
    assert xs[0] == 0 and cut > 0
    masks = [b for b in ys if (sub/f'r-0-{b}.txt').exists()]
    if restrict is not None:
        masks = masks[:restrict]
    if not masks:
        raise ValueError('no sampled quotients')
    samples = [read_sample(sub, n, nx, ny, 0, b) for b in masks]
    forest = records(folder/f'grid-{n}-forests.csv')
    axis = records(folder/f'grid-{n}-x-fixed-0.csv')
    connected = records(folder/f'grid-{n}-connected.csv')
    assert len(forest) == len(axis) == rank+1 and len(connected) == nullity+1
    recovered = []
    for i in range(nx):
        top = max_cycles(rank-i)
        degree = min(top, cut-1)
        needed = max(0, (degree-1 + ny-1)//ny)
        if needed > len(masks):
            continue
        # Known high ordinary y columns give the same high shifted v band
        # by two binomial transforms, including the change x=1+u.
        tail = [0]*(nullity+1)
        for v in high:
            x, y, c = (int(v[key]) for key in ('x_degree','y_degree','coefficient'))
            if x < i:
                continue
            a = c*comb(x,i)
            for j in range(cut, y+1):
                tail[j] = (tail[j] + a*comb(y,j)) & MASK
        assert not any(tail[top+1:])
        crt = Interpolation(ny, masks[:needed])
        obs = []
        for b, sample in zip(masks[:needed], samples):
            known = rem(tail, modulus(ny,b))
            obs.append([(sample[j][i]-known[j]) & MASK for j in range(ny)])
        base = crt.run(obs)
        product = [1]
        for b in masks[:needed]:
            product = mul(product,modulus(ny,b))
        assert len(product) == ny*needed+1 and product[0] == 1
        # Two other coprime monic factors v and v+1 are supplied by
        # exact forest and zero-axis polynomials in the shifted x basis.
        at_zero = int(forest[i]['subgraph_count']) & MASK
        at_minus = int(axis[i]['shifted_coefficient']) & MASK
        constant = (at_zero-evaluation(tail,0)-evaluation(base,0)) & MASK
        last_value = (at_minus-evaluation(tail,-1)-evaluation(base,-1)) & MASK
        slope = (constant-last_value*pow(evaluation(product,-1),-1,MASK+1)) & MASK
        lift = mul(product,[constant,slope])
        unknown = [((base[j] if j<len(base) else 0)+c) & MASK for j,c in enumerate(lift)]
        assert not any(unknown[degree+1:])
        row = [((unknown[j] if j<len(unknown) else 0)+c) & MASK for j,c in enumerate(tail)]
        assert evaluation(row,0) == at_zero and evaluation(row,-1) == at_minus
        for b, sample in zip(masks,samples):
            assert rem(row,modulus(ny,b)) == [s[i] for s in sample]
        expected = sum(comb(x,i)*z for x,y,z in front if x>=i and y==top) & MASK
        assert row[top] == expected
        if i==0:
            assert row == [int(r['subgraph_count']) & MASK for r in connected]
        recovered.append((i,row))
    if recovered:
        with destination.open('w', newline='') as stream:
            out = csv.writer(stream,lineterminator='\n')
            out.writerow(('components_minus_one','cycle_rank','edge_subsets_mod_2_32'))
            for i,row in recovered:
                out.writerows((i,j,a) for j,a in enumerate(row[:max_cycles(rank-i)+1]))
    print(n,'samples',len(masks),'rows',len(recovered),'first',recovered[0][0] if recovered else None,
          'last',recovered[-1][0] if recovered else None,'supported entries',
          sum(max_cycles(rank-i)+1 for i,_ in recovered),flush=True)
    return recovered


if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('side',type=int);arg.add_argument('folder',type=Path);arg.add_argument('output',type=Path)
    arg.add_argument('--samples',type=int)
    a=arg.parse_args()
    reconstruct(a.side,a.folder,a.output,a.samples)
