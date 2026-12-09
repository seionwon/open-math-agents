"""Cyclic quotient algorithm for adjacent transpositions on S_n, n>=1."""
from cmath import exp, pi
from itertools import permutations
from math import factorial
import numpy as np


def centered(word):
    return tuple((x-word[0]) % len(word) for x in word)


def neighbors(word):
    for i in range(len(word)-1):
        row=list(word)
        row[i],row[i+1]=row[i+1],row[i]
        yield tuple(row)


def phase_blocks(n):
    reps=[(0,)+r for r in permutations(range(1,n))]
    index={v:i for i,v in enumerate(reps)}
    moves=[[(index[centered(w)],w[0]) for w in neighbors(v)] for v in reps]
    for k in range(n):
        B=np.zeros((len(reps),len(reps)),dtype=complex)
        weights=[exp(-2j*pi*k*h/n) for h in range(n)]
        for i,steps in enumerate(moves):
            for j,h in steps: B[i,j]+=weights[h]
        yield B


def adjacency(n):
    words=list(permutations(range(n)))
    index={v:i for i,v in enumerate(words)}
    A=np.zeros((len(words),len(words)))
    for i,v in enumerate(words):
        for w in neighbors(v): A[i,index[w]]+=1
    return A


if __name__=='__main__':
    for n in range(1,7):
        blocks=list(phase_blocks(n))
        assert len(blocks)==n and len(blocks[0])==factorial(n-1)
        assert all(np.allclose(B,B.conj().T,atol=1e-14) for B in blocks)
        spectrum=np.sort(np.concatenate([np.linalg.eigvalsh(B) for B in blocks]))
        full=np.linalg.eigvalsh(adjacency(n))
        error=np.max(np.abs(spectrum-full))
        assert error < 1e-11
        print(n, factorial(n), factorial(n-1), format(error,'.3g'))
    for B in phase_blocks(4):
        print('n=4 block characteristic coefficients:',np.rint(np.poly(B).real).astype(int).tolist())
