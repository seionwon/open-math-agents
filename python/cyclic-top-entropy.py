"""Exact enumeration for unordered top-m zero-prefix positions on a cyclic word."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, log2


def zeros(bits, n):
    mask = (1 << n) - 1
    if bits == 0:
        return [n] * n
    doubled = bits | (bits << n)
    return [((doubled >> i) & -(doubled >> i)).bit_length() - 1 for i in range(n)]


def entropy(counts, total):
    return sum(c / total * log2(total / c) for c in counts.values())


def check(n):
    total = 1 << n
    ms = sorted({1, min(2, n), min(4, n), max(1, n//3)})
    ts = list(range(1, min(5, n//2-1)+1))
    outputs = {m: Counter() for m in ms}
    moment = {t: [0,0,0] for t in ts}
    good_fibers = defaultdict(Counter)
    for bits in range(total):
        lengths = zeros(bits, n)
        order = sorted(range(n), key=lambda i: (-lengths[i], i))
        selected = {m: frozenset(order[:m]) for m in ms}
        for m in ms:
            outputs[m][selected[m]] += 1
        for t in ts:
            long = {i for i in range(n) if lengths[i] >= t}
            starts = {i for i in long if bits & (1 << ((i-1) % n))}
            a, b = len(long), len(starts)
            moment[t][0] += a
            moment[t][1] += b
            moment[t][2] += b*b
            for m, S in selected.items():
                if a > m:
                    continue
                assert long <= S
                for r in range(1, min(3,m,b)+1):
                    good_fibers[t,m,r][S] += 1
    for t, (a,b,b2) in moment.items():
        p = Fraction(1, 2**(t+1))
        assert Fraction(a,total) == 2*n*p
        assert Fraction(b,total) == n*p
        assert Fraction(b2,total) - (n*p)**2 == n*p-n*(2*t+1)*p*p
    for (t,m,r), counts in good_fibers.items():
        cap = Fraction(comb(m,r), 2**(r*(t+1)))
        assert max(counts.values()) <= cap*total
        g = Fraction(sum(counts.values()),total)
        assert entropy(outputs[m],total) + 1e-12 >= g*log2(g/cap)
    for m in ms:
        assert entropy(outputs[m],total) <= log2(comb(n,m)) + 1e-12
    return len(good_fibers), {m: round(entropy(outputs[m],total),6) for m in ms}


if __name__ == '__main__':
    cases = 0
    for n in range(4,17):
        c,h = check(n)
        cases += c
        if n in (8,12,16):
            print('n =', n, 'entropy in bits by m:', h)
    print(sum(2**n for n in range(4,17)), 'words checked;', cases, 'good-event cases')
