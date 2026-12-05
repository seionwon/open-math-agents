"""Multiplicity of contiguous inverse-palindrome factorizations (MathOverflow 200762)."""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import comb, isqrt
import argparse


def reflection(n, mask):
    p = []
    start = 0
    for end in range(1, n + 1):
        if end == n or mask & (1 << (end - 1)):
            p.extend(range(end - 1, start - 1, -1))
            start = end
    return p


def cycles(left, right):
    unseen = (1 << len(left)) - 1
    count = 0
    while unseen:
        i = (unseen & -unseen).bit_length() - 1
        count += 1
        while unseen & (1 << i):
            unseen ^= 1 << i
            i = right[left[i]]
    return count


def second_moments(limit):
    """Coefficient of q^i = number of ordered pairs having i joint components."""
    indecomposable = [[0]]
    moments = [[1]]
    for n in range(1, limit + 1):
        full = (1 << (n - 1)) - 1
        perms = [reflection(n, mask) for mask in range(full + 1)]
        atom = [0] * (n + 1)
        for left, perm in enumerate(perms):
            available = full ^ left
            right = available
            while True:
                atom[cycles(perm, perms[right])] += 1
                if right == 0:
                    break
                right = (right - 1) & available
        assert sum(atom) == 3 ** (n - 1)
        indecomposable.append(atom)
        total = [0] * (n + 1)
        for length in range(1, n + 1):
            for i, a in enumerate(indecomposable[length]):
                for j, b in enumerate(moments[n - length]):
                    total[i + j] += a * b
        assert sum(total) == 4 ** (n - 1) and total[-1] == 2 ** (n - 1)
        if n >= 2:
            assert total[-2] == n * 2 ** (n - 2)
        moments.append(total)
    return moments


def rate_bounds(moments, q, precision=100000):
    """Rational enclosure for the exponential growth rate of the second moment."""
    k = len(moments) - 1
    if k < 2:
        return None
    m = [sum(c * q ** i for i, c in enumerate(row)) for row in moments]
    atoms = [0]
    for n in range(1, k + 1):
        atoms.append(m[n] - sum(atoms[j] * m[n - j] for j in range(1, n)))
    scale = 10 ** 8
    top = isqrt(scale ** 2 // q)
    t = Fraction(top + (top ** 2 * q < scale ** 2), scale)
    a = 6 * t * q ** 2
    majorant = [0, q, q ** 2 * (1 + 2 * t)]
    while len(majorant) <= k + 1:
        majorant.append(q * majorant[-1] + a * majorant[-2])

    def possible_above(x, include_tail):
        poly = sum(Fraction(v, 1) / x ** j for j, v in enumerate(atoms) if v)
        if not include_tail:
            return poly >= 1
        denominator = 1 - q / x - a / x ** 2
        if denominator <= 0:
            return True
        tail = (majorant[k + 1] / x ** (k + 1) +
                a * majorant[k] / x ** (k + 2)) / denominator
        return poly + tail >= 1

    def bound(include_tail):
        lo, hi = q * precision, 8 * q * precision
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if possible_above(Fraction(mid, precision), include_tail):
                lo = mid
            else:
                hi = mid
        return (hi if include_tail else lo) / precision
    return bound(False), bound(True)


def distribution(n, q):
    """Full histogram by inclusion and exclusion, including all words in bin 0."""
    perms = [reflection(n, mask) for mask in range(1 << max(n - 1, 0))]
    counts = [0] * (len(perms) + 1)
    for family in range(1 << len(perms)):
        parent = list(range(2 * n))

        def find(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        for index, perm in enumerate(perms):
            if family & (1 << index):
                for i, j in enumerate(perm):
                    parent[find(i)] = find(n + j)
        components = len({find(i) for i in range(2 * n)})
        counts[family.bit_count()] += q ** components
    return {m: sum((-1) ** (k - m) * comb(k, m) * counts[k]
                   for k in range(m, len(counts))) for m in range(len(counts))}


def direct(word):
    """Dynamic program on the original letters, with ranks 0/1, 2/3, ... inverse."""
    dp = [1] + [0] * (len(word) // 2)
    for end in range(1, len(dp)):
        for start in range(end):
            if all(word[2 * start + j] ^ 1 == word[2 * end - 1 - j]
                   for j in range(end - start)):
                dp[end] += dp[start]
    return dp[-1]


def verify(moments):
    for q, bound in [(2, 7), (4, 4)]:
        for n in range(min(bound, len(moments) - 1) + 1):
            data = Counter(direct(w) for w in product(range(q), repeat=2 * n))
            actual = sum(k * k * v for k, v in data.items())
            assert actual == sum(a * q ** i for i, a in enumerate(moments[n]))
            if n <= 4:
                assert data == Counter(distribution(n, q))
    assert direct((0, 2, 3, 4, 5, 1)) == 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=11)
    parser.add_argument("--alphabet", type=int, default=2)
    args = parser.parse_args()
    if args.limit < 0 or args.alphabet < 2 or args.alphabet % 2:
        parser.error("use a nonnegative limit and positive even alphabet size")
    moments = second_moments(args.limit)
    verify(moments)
    for q in (2, 4, 6, 8):
        print("Growth interval", q, rate_bounds(moments, q), flush=True)
    for n, coefficients in enumerate(moments):
        value = sum(c * args.alphabet ** i for i, c in enumerate(coefficients))
        print(n, value, coefficients)
