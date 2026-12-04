"""Find complete bipartite subgraphs and compute exact planted-search bounds.

An input JSON file has "columns" (an integer) and "rows" (lists of adjacent
zero-based column numbers). The search outputs one verified witness or null.
The exhaustive mode is complete when 0 <= seed size <= requested row count.
The arithmetic routines also accept fractions for exact small-case checks.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import comb


def bit_indices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


def binomial(n, k):
    if k < 0 or k > n:
        return 0
    return comb(n, k)


def intersect_seed(rows, total_columns, seed):
    common = (1 << total_columns) - 1
    for row in seed:
        common &= rows[row]
    return common


def search(rows, total_columns, k, r, seed_size, *, exhaustive=False):
    if not 0 <= seed_size <= k or min(k, r, total_columns) < 0:
        raise ValueError("require 0 <= seed_size <= k and nonnegative dimensions")
    if k > len(rows) or r > total_columns:
        return None
    full = (1 << total_columns) - 1
    if any(mask < 0 or (mask & full) != mask for mask in rows):
        raise ValueError("row contains a column outside the graph")
    for seed in combinations(range(len(rows)), seed_size):
        common = intersect_seed(rows, total_columns, seed)
        size = common.bit_count()
        if size < r or (not exhaustive and size != r):
            continue
        for right in combinations(bit_indices(common), r):
            right_mask = sum(1 << j for j in right)
            left = [i for i, row in enumerate(rows) if row & right_mask == right_mask]
            if len(left) >= k:
                return tuple(left[:k]), right
    return None


def candidate_checks(rows, total_columns, t, r):
    """Count right-subset witnesses with multiplicities before verification."""
    return sum(binomial(intersect_seed(rows, total_columns, seed).bit_count(), r)
               for seed in combinations(range(len(rows)), t))


def expected_checks(M, N, planted_rows, planted_columns, t, r, p):
    """Expected exhaustive checks in the Bernoulli model with forced planted edges."""
    if not (0 <= planted_rows <= M and 0 <= planted_columns <= N
            and t >= 0 and r >= 0 and 0 <= p <= 1):
        raise ValueError("invalid graph sizes or probability")
    if t > M or r > N:
        return 0
    value = 0
    for a in range(max(0, t - (M - planted_rows)), min(t, planted_rows) + 1):
        row_choices = binomial(planted_rows, a) * binomial(M - planted_rows, t - a)
        for b in range(max(0, r - (N - planted_columns)), min(r, planted_columns) + 1):
            col_choices = binomial(planted_columns, b) * binomial(N - planted_columns, r - b)
            value += row_choices * col_choices * p ** (t * r - a * b)
    return value


def planted_success_bound(k, off_columns, t, p):
    if not 1 <= t <= k or off_columns < 0 or not 0 <= p <= 1:
        raise ValueError("need 1 <= t <= k, nonnegative outside column count, and 0 <= p <= 1")
    return 1 - (1 - (1 - p ** t) ** off_columns) ** (k // t)


def known_right_recovery(k, outside_rows, r, p):
    """Best exact label-recovery probability when the planted right side is revealed."""
    q = p ** r
    return sum(binomial(outside_rows, b) * q ** b * (1 - q) ** (outside_rows - b)
               / binomial(k + b, k) for b in range(outside_rows + 1))


def encode_input(record):
    n = record["columns"]
    if not isinstance(n, int) or n < 0:
        raise ValueError("columns must be a nonnegative integer")
    rows = []
    for neighbors in record["rows"]:
        if any(not isinstance(j, int) or not 0 <= j < n for j in neighbors):
            raise ValueError("invalid column")
        rows.append(sum(1 << j for j in set(neighbors)))
    return rows, n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    find = sub.add_parser("find")
    find.add_argument("graph")
    for flag in ("k", "r", "t"):
        find.add_argument(flag, type=int)
    find.add_argument("--exhaustive", action="store_true")
    bounds = sub.add_parser("bounds")
    for flag in ("M", "N", "k", "r", "t"):
        bounds.add_argument(flag, type=int)
    bounds.add_argument("p", type=Fraction)
    args = parser.parse_args()
    if args.action == "find":
        with open(args.graph) as stream:
            rows, n = encode_input(json.load(stream))
        witness = search(rows, n, args.k, args.r, args.t, exhaustive=args.exhaustive)
        print(json.dumps(None if witness is None else dict(left=witness[0], right=witness[1])))
    else:
        args_info = args.M, args.N, args.k, args.r, args.t, args.r, args.p
        print("planted fast-search success >=", planted_success_bound(args.k, args.N - args.r, args.t, args.p))
        print("expected planted fallback checks =", expected_checks(*args_info))
        print("expected null fallback checks =", expected_checks(args.M, args.N, 0, 0, args.t, args.r, args.p))
        print("expected additional planted-size bicliques =",
              expected_checks(args.M, args.N, args.k, args.r, args.k, args.r, args.p) - 1)
        print("optimal exact recovery with known right side =", known_right_recovery(args.k, args.M - args.k, args.r, args.p))


if __name__ == "__main__":
    main()
