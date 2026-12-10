"""Exact LIS-minimum survival counts from two tableau paths meeting at a pivot."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial

from lis_factorial import dimensions, extend_top, starts


@cache
def no_birth_weight(shape, steps):
    """Count final insertion tableaux with a shape path avoiding row one."""
    if steps == 0:
        return dimensions(sum(shape))[shape]
    total = 0
    for row in range(1, len(shape) + 1):
        if row < len(shape) and shape[row] == shape[row - 1]:
            continue
        grown = list(shape)
        if row == len(shape):
            grown.append(1)
        else:
            grown[row] += 1
        total += no_birth_weight(tuple(grown), steps - 1)
    return total


def by_pivot(n, k, j):
    """Count permutations with no LIS end in the final k places and pivot n-j+1."""
    m = n - k - j
    if m < 0 or j < 1:
        return 0
    return sum(no_birth_weight(shape, k) * no_birth_weight(extend_top(shape, 1), j - 1)
               for shape in dimensions(m))


def count_survival(n, k):
    return sum(by_pivot(n, k, j) for j in range(1, n - k + 1))


def terminal_data(word):
    lengths = []
    for i, x in enumerate(word):
        lengths.append(1 + max((lengths[j] for j in range(i) if word[j] < x), default=0))
    length = max(lengths)
    endpoints = [i for i, value in enumerate(lengths) if value == length]
    return max(endpoints), min(word[i] for i in endpoints)


def verify(exhaustive, shapes):
    print('n survival counts for k=0,...,n')
    for n in range(1, shapes + 1):
        totals = [count_survival(n, k) for k in range(n + 1)]
        assert totals[0] == factorial(n) and totals[-1] == 0
        assert all(a >= b for a, b in zip(totals, totals[1:]))
        if n <= exhaustive:
            observed = Counter()
            starts_seen = Counter()
            for word in permutations(range(1, n + 1)):
                last_index, pivot = terminal_data(word)
                j = n - pivot + 1
                for k in range(n - last_index):
                    observed[k, j] += 1
                minimum = starts(word)[1]
                for k in range(minimum):
                    starts_seen[k] += 1
            for k in range(n + 1):
                assert totals[k] == starts_seen[k]
                for j in range(1, n + 1):
                    actual = observed[k, j]
                    predicted = by_pivot(n, k, j)
                    assert predicted == actual, (n,k,j,actual,predicted)
            print(n, *totals, flush=True)
    print(f'All individual pivot counts and survival counts match {sum(factorial(i) for i in range(1, exhaustive + 1)):,} permutations through n={exhaustive}.')
    print(f'Normalization and monotonicity checked through n={shapes}.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--exhaustive', type=int, default=9)
    parser.add_argument('--shapes', type=int, default=24)
    args = parser.parse_args()
    verify(args.exhaustive, args.shapes)
