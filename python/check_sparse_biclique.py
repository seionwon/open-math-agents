"""Independent exhaustive checks of small labeled bipartite graphs."""
from fractions import Fraction
from itertools import combinations
from math import comb
from SparseBiclique import candidate_checks, expected_checks, known_right_recovery, planted_success_bound, search


def brute_force(rows, columns, k, r):
    return any(all(rows[i] & (1 << j) for i in left for j in right)
               for left in combinations(range(len(rows)), k)
               for right in combinations(range(columns), r))


def validate():
    M = N = 3
    p = Fraction(1, 3)
    all_values = [(mask, [(mask >> (N*i)) & ((1 << N) - 1) for i in range(M)])
                  for mask in range(1 << (M*N))]
    count = 0
    for _, rows in all_values:
        for k in range(M + 1):
            for r in range(N + 1):
                expected = brute_force(rows, N, k, r)
                for t in range(k + 1):
                    witness = search(rows, N, k, r, t, exhaustive=True)
                    quick = search(rows, N, k, r, t)
                    assert (witness is not None) == expected
                    for pair in (witness, quick):
                        if pair:
                            left, right = pair
                            assert len(left) == k and len(right) == r
                            assert all(rows[i] & (1 << j) for i in left for j in right)
                    count += 1
    print(count, "search comparisons with brute force passed")

    k, r = 2, 2
    plant = (1 << r) - 1
    totals = [0] * (k + 1)
    successes = [0] * (k + 1)
    posterior = Fraction(0)
    for mask, rows in all_values:
        ones = mask.bit_count()
        mass = p ** ones * (1 - p) ** (M * N - ones)
        forced = [row | plant if i < k else row for i, row in enumerate(rows)]
        for t in range(1, k + 1):
            totals[t] += mass * candidate_checks(forced, N, t, r)
            if search(forced, N, k, r, t):
                successes[t] += mass
        compatible = sum(row & plant == plant for row in forced)
        posterior += mass / comb(compatible, k)
    assert posterior == known_right_recovery(k, M - k, r, p)
    for t in range(1, k + 1):
        assert totals[t] == expected_checks(M, N, k, r, t, r, p)
        bound = planted_success_bound(k, N-r, t, p)
        assert successes[t] >= bound
        print("t =", t, "expected checks", totals[t], "fast success", successes[t], "lower bound", bound)
    print("optimal exact label recovery with columns known =", posterior)


if __name__ == "__main__":
    validate()
