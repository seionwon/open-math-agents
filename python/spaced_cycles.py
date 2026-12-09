"""Exact Bell coefficients and two independent checks for MathOverflow 168885."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial


def add(first, second):
    result = [0] * max(len(first), len(second))
    for poly in (first, second):
        for i, value in enumerate(poly):
            result[i] += value
    return result


def multiply(first, second):
    result = [0] * (len(first) + len(second) - 1)
    for i, value in enumerate(first):
        for j, other in enumerate(second):
            result[i + j] += value * other
    return result


@lru_cache(None)
def repeat_polynomial(length, selected):
    """Count color words. Bit i enforces a repeated color at position i+2."""
    ways = [1]
    for position in range(length):
        required = position > 0 and (selected >> (position - 1)) & 1
        new = [0] * (len(ways) + 1)
        for r, value in enumerate(ways):
            new[r] += r * value
            if not required:
                new[r + 1] += value
        ways = new
    falling, result = [1], [0]
    for r, value in enumerate(ways):
        result = add(result, [value * v for v in falling])
        falling = multiply(falling, [-r, 1])
    return result


@lru_cache(None)
def diagonal_polynomial(s):
    """Q_s, in ascending monomial order. Valid for all d >= max(1,s)."""
    total = [0]
    for selected in range(1 << s):
        mirrored = sum(((selected >> i) & 1) << (s - 1 - i) for i in range(s))
        total = add(total, multiply(repeat_polynomial(s + 1, selected),
                                    repeat_polynomial(s + 1, mirrored)))
    return total


@lru_cache(None)
def bell(n):
    if n == 0:
        return 1
    return sum(comb(n - 1, k) * bell(k) for k in range(n))


def bell_count(n, d):
    if d < 1 or n < 0 or n > 3 * d:
        raise ValueError("Requires positive d and 0 <= n <= 3d")
    if n <= 2 * d:
        return bell(max(0, n - d + 1))
    s = n - 2 * d
    return sum(c * bell(d - s - 1 + j) for j, c in enumerate(diagonal_polynomial(s)) if c)


def cycle_partition_count(n, d):
    """Independent exact enumeration by the cycle containing the least label."""
    @lru_cache(None)
    def count(mask):
        if mask == 0:
            return 1
        first = (mask & -mask).bit_length() - 1

        def extend(chosen, last, length):
            total = factorial(length - 1) * count(mask ^ chosen)
            available = mask & ~((1 << (last + d)) - 1)
            while available:
                element = available & -available
                available ^= element
                total += extend(chosen | element, element.bit_length() - 1, length + 1)
            return total

        return extend(1 << first, first, 1)

    return count((1 << n) - 1)


def brute_counts(n):
    """Inspect actual permutation cycles, for all d at once."""
    mins = Counter()
    for perm in permutations(range(n)):
        seen = set()
        smallest = n + 1
        for v in range(n):
            if v in seen:
                continue
            block, w = [], v
            while w not in seen:
                seen.add(w)
                block.append(w)
                w = perm[w]
            block.sort()
            for a, b in zip(block, block[1:]):
                smallest = min(smallest, b - a)
        mins[smallest] += 1
    return [sum(v for gap, v in mins.items() if gap >= d) for d in range(1, n + 2)]


if __name__ == "__main__":
    for s in range(7):
        print("s =", s, "Q_s coefficients =", diagonal_polynomial(s))
    checks = exact = 0
    for n in range(9):
        for d, expected in enumerate(brute_counts(n), 1):
            if n <= 3 * d:
                assert bell_count(n, d) == expected, (n, d, expected)
                checks += 1
    for n in range(22):
        for d in range(max(1, (n + 2) // 3), n + 3):
            expected = cycle_partition_count(n, d)
            assert bell_count(n, d) == expected, (n, d, expected)
            exact += 1
    print("Actual permutation checks:", checks, "through n=8")
    print("Independent subset recurrence checks:", exact, "through n=21")
    print("d=2, n=4,5,6:", [bell_count(n, 2) for n in (4, 5, 6)])
    print("d=5, n=10,...,15:", [bell_count(n, 5) for n in range(10, 16)])
