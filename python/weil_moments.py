"""Independently count smooth odd-degree models and rational points over finite fields."""
from fractions import Fraction
from itertools import product


class Field:
    """A small prime field or F_p[t]/(t^2+1) with p=3 mod 4."""
    def __init__(self, p, extension=1):
        if extension not in (1, 2) or (extension == 2 and p % 4 != 3):
            raise ValueError("unsupported field")
        self.q = q = p**extension
        self.p = p

        def add(x, y):
            return ((x % p + y % p) % p) + p*((x//p+y//p) % p)

        def mul(x, y):
            i, j = x % p, x//p
            a, b = y % p, y//p
            return (i*a-j*b) % p + p*((i*b+j*a) % p)

        self.add = [[add(x, y) for y in range(q)] for x in range(q)]
        self.mul = [[mul(x, y) for y in range(q)] for x in range(q)]
        self.neg = [next(y for y in range(q) if add(x, y) == 0) for x in range(q)]
        self.inv = [0] + [next(y for y in range(q) if mul(x, y) == 1)
                          for x in range(1, q)]
        self.roots = [sum(mul(y, y) == x for y in range(q)) for x in range(q)]

    @staticmethod
    def trim(p):
        while p and p[-1] == 0:
            p.pop()
        return p

    def squarefree(self, f):
        a = list(f)
        b = self.trim([self.mul[i % self.p][f[i]] for i in range(1, len(f))])
        while b:
            while len(a) >= len(b):
                c = self.neg[self.mul[a[-1]][self.inv[b[-1]]]]
                offset = len(a)-len(b)
                for j, y in enumerate(b):
                    a[offset+j] = self.add[a[offset+j]][self.mul[c][y]]
                self.trim(a)
            a, b = b, a
        return len(a) == 1

    def eval(self, f, x):
        v = 0
        for c in reversed(f):
            v = self.add[c][self.mul[x][v]]
        return v


def audit(field, g):
    q, d = field.q, 2*g+1
    count = total = sq = diag = cross = 0
    for coeffs in product(range(q), repeat=d):
        f = coeffs+(1,)
        if not field.squarefree(f):
            continue
        row = [field.roots[field.eval(f, x)]-1 for x in range(q)]
        points = 1+sum(a+1 for a in row)
        error = points-(q+1)
        count += 1
        total += error
        sq += error**2
        diag += row[0]**2
        cross += row[0]*row[1]
    assert count == q**d-q**(d-1) and total == 0
    assert (q+1)*diag == (q-1)*(q**d+1)
    assert cross == (q-1)*g-1
    assert (q+1)*sq == q*(q-1)*(q**d+1)+q*(q-1)*(q+1)*((q-1)*g-1)
    print(q, g, count, diag, cross, Fraction(sq, count), flush=True)
    return count


if __name__ == "__main__":
    total = 0
    for p, r, genera in [(3, 1, range(1, 5)), (5, 1, range(1, 4)),
                          (7, 1, range(1, 3)), (11, 1, [1]), (13, 1, [1]),
                          (3, 2, [1, 2])]:
        field = Field(p, r)
        for g in genera:
            total += audit(field, g)
    print(total, "smooth models checked")
