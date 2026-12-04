"""Construct a one-pair permanent increment on the uniquely matchable minor class.

Square 0/1 matrices are tuples of row bit masks. The transformation uses only
augmenting paths, cycle tests and edge operations. Brute-force counts in the
independent checks below are used exclusively as test oracles.
"""
from itertools import permutations
from random import Random


def columns(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def find_matching(rows):
    """Return one perfect matching, or None when an augmenting path fails."""
    owner = [-1] * len(rows)
    for root in range(len(rows)):
        seen = set()

        def augment(row):
            for col in columns(rows[row]):
                if col in seen:
                    continue
                seen.add(col)
                if owner[col] == -1 or augment(owner[col]):
                    owner[col] = row
                    return True
            return False

        if not augment(root):
            return None
    paired = [None] * len(rows)
    for col, row in enumerate(owner):
        paired[row] = col
    return tuple(paired)


def contracted(rows, baseline):
    return tuple(sum(1 << j for j, col in enumerate(baseline)
                     if i != j and row & (1 << col))
                 for i, row in enumerate(rows))


def transitive_closure(arcs):
    """Positive paths. In particular, a diagonal bit means a nonempty cycle."""
    reached = list(arcs)
    for k in range(len(arcs)):
        for i in range(len(arcs)):
            if reached[i] & (1 << k):
                reached[i] |= reached[k]
    return reached


def matching_gain(base_rows, rows, baseline):
    """Decide whether a supergraph has more matchings, using one fixed matching."""
    arcs = contracted(rows, baseline)
    old = contracted(base_rows, baseline)
    reached = transitive_closure(arcs)
    return any(reached[j] & (1 << i)
               for i, exits in enumerate(arcs) for j in columns(exits & ~old[i]))


def unique(rows):
    matching = find_matching(rows)
    if matching is None:
        return False
    reached = transitive_closure(contracted(rows, matching))
    return not any(mask & (1 << i) for i, mask in enumerate(reached))


def minor(rows, i, j):
    low = (1 << j) - 1
    return tuple((row & low) | ((row >> (j + 1)) << j)
                 for k, row in enumerate(rows) if k != i)


def border(rows, i, j):
    n = len(rows)
    return tuple(row | ((1 << n) if k == i else 0)
                 for k, row in enumerate(rows)) + ((1 << j) | (1 << n),)


def increment_on_unique_minor(rows):
    """Return an incremented graph, or None when this sufficient test fails."""
    n = len(rows)
    if any(row < 0 or row >= 1 << n for row in rows):
        raise ValueError("entries outside the square matrix")
    if n == 0:
        return (3, 3)
    if find_matching(rows) is None:
        return (1,)
    for i in range(n):
        for j in range(n):
            if unique(minor(rows, i, j)):
                return border(rows, i, j)
    return None


def self_test():
    def as_rows(bits, n):
        return tuple((bits >> (i * n)) & ((1 << n) - 1) for i in range(n))

    def count(rows):
        return sum(all(row & (1 << col) for row, col in zip(rows, perm))
                   for perm in permutations(range(len(rows))))

    matrices = borders = baseline_pairs = increments = 0
    for n in range(5):
        full = (1 << (n * n)) - 1
        perms = tuple(sum(1 << (n * i + col) for i, col in enumerate(p))
                      for p in permutations(range(n)))
        counts = [sum(p & bits == p for p in perms) for bits in range(full + 1)]
        for bits, value in enumerate(counts):
            rows = as_rows(bits, n)
            matrices += 1
            matched = find_matching(rows)
            assert (matched is not None) == bool(value)
            assert unique(rows) == (value == 1)
            # All borders through n=3; deterministic spread on 4x4 inputs.
            if n <= 3 or bits % 257 == 0:
                for i in range(n):
                    for j in range(n):
                        cropped = minor(rows, i, j)
                        assert count(border(rows, i, j)) == value + count(cropped)
                        borders += 1
                incremented = increment_on_unique_minor(rows)
                if incremented is not None:
                    assert count(incremented) == value + 1
                    increments += 1
            # All inclusions A0 <= A with matchable baseline through n=3.
            if n <= 3 and matched is not None:
                vacant = full ^ bits
                added = vacant
                while True:
                    larger = bits | added
                    assert matching_gain(rows, as_rows(larger, n), matched) == (counts[larger] > value)
                    baseline_pairs += 1
                    if added == 0:
                        break
                    added = (added - 1) & vacant
    rng = Random(403860)
    for _ in range(2000):
        n = rng.randrange(4, 8)
        base = tuple(rng.getrandbits(n) | (1 << i) for i in range(n))
        rows = tuple(row | rng.getrandbits(n) for row in base)
        baseline = list(range(n))
        if rng.randrange(2):
            # Include multiple valid choices of the initial matching.
            baseline = find_matching(base)
        assert matching_gain(base, rows, baseline) == (count(rows) > count(base))
        baseline_pairs += 1
    assert increment_on_unique_minor((7, 7, 7)) is None
    print(f"{matrices} matrices checked for existence and uniqueness; {borders} borders; "
          f"{increments} successful increments; {baseline_pairs} graph pairs checked for matching gain")


if __name__ == "__main__":
    self_test()
