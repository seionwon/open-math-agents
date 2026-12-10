"""Exact checks for factorial moments of the largest possible start of a longest increasing subsequence."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, factorial


def starts(word):
    """Return the length, smallest start, and largest start, using values 1,...,n."""
    tails = [1] * len(word)
    for i in reversed(range(len(word))):
        tails[i] = 1 + max((tails[j] for j in range(i+1, len(word)) if word[i] < word[j]), default=0)
    length = max(tails, default=0)
    options = [x for x, r in zip(word, tails) if r == length]
    return length, min(options, default=0), max(options, default=0)


@cache
def dimensions(n):
    """Count standard tableaux by adding the largest entry at an outer corner."""
    if n == 0:
        return {(): 1}
    result = Counter()
    for shape, count in dimensions(n-1).items():
        for i in range(len(shape)+1):
            if i < len(shape) and i > 0 and shape[i-1] == shape[i]:
                continue
            new = list(shape)
            if i == len(shape):
                new.append(1)
            else:
                new[i] += 1
            result[tuple(new)] += count
    return dict(result)


def extend_top(shape, k):
    return (shape[0]+k, *shape[1:]) if shape else (k,)


def shape_pair_sum(n, k):
    small, large = dimensions(n), dimensions(n+k)
    result = sum(d * large[extend_top(shape, k)] for shape, d in small.items())
    assert sum(d*d for d in small.values()) == factorial(n)
    assert sum(d*d for d in large.values()) == factorial(n+k)
    assert result*result <= factorial(n)*factorial(n+k)
    return result


def check(max_perm, max_shape):
    print('n min_start_sum max_start_sum max_pair_sum')
    for n in range(1, max_perm+1):
        counts = Counter()
        min_total = 0
        for word in permutations(range(1, n+1)):
            _, minimum, maximum = starts(word)
            counts[maximum] += 1
            min_total += minimum
        for k in range(1, 7):
            counted = sum(freq*comb(a+k-1, k) for a, freq in counts.items())
            assert counted == shape_pair_sum(n, k), (n,k)
        print(n, min_total, shape_pair_sum(n,1), shape_pair_sum(n,2))
    for n in range(1, max_shape+1):
        for k in range(1, 7):
            shape_pair_sum(n,k)
    print(f'All six factorial moments checked by direct enumeration through n={max_perm}; dimension bounds through n={max_shape}.')


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--permutations', type=int, default=9)
    parser.add_argument('--shapes', type=int, default=30)
    args = parser.parse_args()
    check(args.permutations, args.shapes)
