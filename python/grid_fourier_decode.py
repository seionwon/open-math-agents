"""Recover exact square-grid rank/nullity and Tutte coefficients from a truncated Fourier transform."""
import argparse
import csv
from pathlib import Path
from grid_coefficients import to_tutte, verify

class FermatTransform:
    def __init__(self, bits):
        self.bits = bits
        self.base = 1 << bits
        self.modulus = self.base + 1
        self.mask = self.base - 1

    def shift(self, a, exponent):
        """Multiply by 2^exponent using a signed cyclic bit shift."""
        exponent %= 2*self.bits
        if exponent >= self.bits:
            a = -a
            exponent -= self.bits
        if not exponent:
            return a % self.modulus
        a %= self.modulus
        return (((a << exponent) & self.mask) - (a >> (self.bits-exponent))) % self.modulus

    @staticmethod
    def reverse(i, order):
        out = 0
        while order > 1:
            out = out*2 + (i & 1)
            i >>= 1
            order >>= 1
        return out

    def transform(self, a, inverse=False):
        """Natural-order radix-two Fourier transform, unnormalized in either direction."""
        n = len(a)
        if n == 1:
            return [a[0] % self.modulus]
        even = self.transform(a[::2],inverse)
        odd = self.transform(a[1::2],inverse)
        step = 2*self.bits//n * (-1 if inverse else 1)
        twiddled = [self.shift(v,j*step) for j,v in enumerate(odd)]
        return ([(v+w) % self.modulus for v,w in zip(even,twiddled)] +
                [(v-w) % self.modulus for v,w in zip(even,twiddled)])

    def interpolate(self, values, order):
        """The first m bit-reversed samples determine the first m polynomial coefficients."""
        m = len(values)
        if not m:
            return []
        if order == m:
            natural = [values[self.reverse(i,order)] for i in range(m)]
            return [self.shift(c,-(m.bit_length()-1)) for c in self.transform(natural,True)]
        half = order//2
        if m <= half:
            return self.interpolate(values,half)
        # Even frequencies determine C=A+B for P=A+X^half B. The remaining
        # odd frequencies give B=(C-P)/2, with X shifted by one root of unity.
        c = self.interpolate(values[:half],half)
        shift = 2*self.bits//order
        cx = self.transform([self.shift(v,i*shift) for i,v in enumerate(c)])
        remainder = [self.shift(cx[self.reverse(i,half)]-v,-1)
                     for i,v in enumerate(values[half:])]
        b = [self.shift(v,-i*shift) for i,v in enumerate(self.interpolate(remainder,half))]
        return [(v-(b[i] if i<len(b) else 0)) % self.modulus for i,v in enumerate(c)] + b

def decode(paths):
    samples = {}
    shape = None
    for path in paths:
        rows = Path(path).read_text().splitlines()
        n,fold,period,index,digit,bits = map(int,rows[0].split())
        header = (n,fold,period,digit,bits)
        if shape is not None and shape != header:
            raise ValueError('inconsistent sample geometry')
        shape = header
        if index in samples or not 0 <= index < period or len(rows) != fold+1:
            raise ValueError('invalid or duplicate sample')
        samples[index] = [int(r,16) for r in rows[1:]]
    if not shape:
        raise ValueError('no input samples')
    n,fold,period,digit,bits = shape
    degree = (n-1)**2
    terms = degree//fold+1
    if (not 0 < terms <= period or period & (period-1) or
            (2*bits)%period or digit<=2*n*(n-1) or bits<n*n*digit):
        raise ValueError('invalid reconstruction parameters')
    ft = FermatTransform(bits)
    values = [samples[ft.reverse(i,period)] for i in range(terms)]
    rank = [[0]*(degree+1) for _ in range(n*n)]
    for j in range(fold):
        packed = ft.interpolate([v[j] for v in values],period)
        for k,number in enumerate(packed):
            exponent = j+k*fold
            if exponent > degree:
                if number: raise ValueError('nonzero coefficient above the degree bound')
                continue
            for row in rank:
                row[exponent] = number & ((1<<digit)-1)
                number >>= digit
            if number: raise ValueError('component exponent lies outside the grid')
    return n,rank

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('samples',nargs='+',type=Path)
    args=parser.parse_args()
    n,rank=decode(args.samples)
    tutte=to_tutte(rank)
    count=verify(n,rank,tutte)
    with args.output.open('w',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(('x_degree','y_degree','coefficient'))
        writer.writerows((i,j,c) for i,row in enumerate(tutte)
                         for j,c in enumerate(row) if c)
    print(f'{n}x{n}: {count} monomials; all edge layers, tree cofactor, and six Ising evaluations checked')
