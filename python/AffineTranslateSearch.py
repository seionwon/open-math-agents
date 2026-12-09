"""Reproduce the finite exceptional-translate reduction for positive integer sets."""
from collections import Counter
from itertools import combinations, product
from math import gcd


def affine_certificate(shape, k):
    """Pick a largest parity fibre, scale its values, and add one opposite label."""
    if len(set(shape)) != len(shape) or len(shape) < (1 << k) or min(shape) < 0:
        raise ValueError("shape must contain at least 2^k distinct nonnegative integers")
    rows = list(zip(shape, shape))
    result = []
    while k:
        even = [(i, x // 2) for i, x in rows if not x % 2]
        odd = [(i, x // 2) for i, x in rows if x % 2]
        rows, other = (even, odd) if len(even) >= len(odd) else (odd, even)
        if other:
            result.append(other[0][0])
            k -= 1
    return tuple(sorted([rows[0][0], *result]))


def exceptional_shifts(certificate):
    """The exact positive integral shifts at which this affine certificate fails."""
    shifts = set()
    for signs in product((-1, 0, 1), repeat=len(certificate)):
        imbalance = sum(signs)
        numerator = -sum(e * x for e, x in zip(signs, certificate))
        if not imbalance and not numerator and any(signs):
            raise ValueError("certificate already has a same-cardinality collision")
        if imbalance > 0 and numerator > 0 and numerator % imbalance == 0:
            shifts.add(numerator // imbalance)
    return sorted(shifts)


def subset_sums_distinct(values, shift=0):
    seen = {0}
    for x in values:
        translated = {v + x + shift for v in seen}
        if not seen.isdisjoint(translated):
            return False
        seen.update(translated)
    return True


def find_witness(shape, shift, size):
    """Search for one dissociated subset, pruning any prefix with a repeated sum."""
    def visit(start, prefix, sums):
        if len(prefix) == size:
            return prefix
        stop = len(shape) - size + len(prefix) + 1
        for i in range(start, stop):
            x = shape[i]
            extra = {s + x + shift for s in sums}
            if extra.isdisjoint(sums):
                ans = visit(i + 1, prefix + (x,), sums | extra)
                if ans is not None:
                    return ans
        return None
    return visit(0, (), {0})


def packing_test(k, q, residue, low, high):
    order = q // gcd(q, residue)
    for u in range(1, k + 2):
        for v in range(min(u, k + 2 - u)):
            if (u - v) % order == 0 and (
                2 * low * u + q * (u * (u - 1) + v * (v - 1)) <= 2 * high * v
            ):
                return False
    return True


def check_shapes(k, width):
    stats = Counter()
    representative = None
    for rest in combinations(range(1, width + 1), (1 << k) - 1):
        shape = (0, *rest)
        cert = affine_certificate(shape, k)
        shifts = exceptional_shifts(cert)
        stats["shapes"] += 1
        stats["exceptional_translates"] += len(shifts)
        if not shifts:
            stats["one_certificate_all_positive_shifts"] += 1
        if shifts and (representative is None or len(shifts) > len(representative[2])):
            representative = (shape, cert, shifts)
        for shift in shifts:
            assert not subset_sums_distinct(cert, shift)
            other = find_witness(shape, shift, k + 1)
            assert other is not None, (shape, shift)
            assert subset_sums_distinct(other, shift)
            stats["recovered"] += 1
        for shift in {1, shape[-1], 3 * shape[-1], 1 + max(shifts, default=0)}:
            assert subset_sums_distinct(cert, shift) == (shift not in shifts)
    return dict(stats), representative


if __name__ == "__main__":
    for k, width in ((2, 24), (3, 16), (4, 17)):
        stats, case = check_shapes(k, width)
        print("k", k, "diameter at most", width, stats, flush=True)
        if case:
            shape, cert, shifts = case
            print("most exceptions in this run", shape, cert, shifts, flush=True)
            print("witness for first exception", shifts[0], find_witness(shape, shifts[0], k + 1), flush=True)
