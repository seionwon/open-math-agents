"""Exact product histograms and finite tail-area comparisons for symmetric Toeplitz permanents."""
from collections import Counter
from itertools import combinations, permutations
from math import prod


def distance_words(n):
    return [tuple(abs(i-j) for i,j in enumerate(p)) for p in permutations(range(n))]


def terms(row, words):
    return Counter(prod(row[j] for j in word) for word in words)


def areas(left, right):
    """Each gap counts all integer thresholds between two consecutive product values."""
    support = sorted(left.keys() | right.keys())
    difference = positive = negative = 0
    for value, following in zip(support, support[1:]):
        difference += right[value] - left[value]
        width = following - value
        positive += max(difference, 0) * width
        negative += max(-difference, 0) * width
    assert positive - negative == sum(v*c for v,c in left.items()) - sum(v*c for v,c in right.items())
    return positive, negative


def compare(primes):
    words = distance_words(len(primes))
    rows = [(row, terms(row, words)) for row in permutations(primes)]
    comparable = crossing = equal = 0
    smallest = None
    for (s, a), (t, b) in combinations(rows, 2):
        assert a != b
        positive, negative = areas(a,b)
        if positive and negative:
            crossing += 1
            gap = abs(positive - negative)
            if smallest is None or gap < smallest[0]:
                smallest = (gap,s,t,positive,negative)
        else:
            comparable += 1
        if positive == negative:
            equal += 1
    print(primes, "dominance-ordered pairs", comparable, "crossings", crossing,
          "equal permanents", equal, "closest crossing", smallest)


if __name__ == "__main__":
    for primes in ((2,3,5), (2,3,5,7), (2,3,5,7,11), (2,7,11,13)):
        compare(primes)
    a = terms((2,7,11,13),distance_words(4))
    b = terms((13,2,7,11),distance_words(4))
    print("counterexample areas",areas(a,b),"second moments",
          sum(v*v*c for v,c in a.items()),sum(v*v*c for v,c in b.items()))
