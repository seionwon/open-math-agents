"""Exact stopping cylinders of the ternary map from MathOverflow 507809."""
from fractions import Fraction
from math import comb, exp, log, log2


def step(u):
    q, r = divmod(u, 3)
    return 4 * q if r == 0 else 2 * q + r // 2


def survives(u, n):
    current = u
    for _ in range(n):
        current = step(current)
        if current < u:
            return False
    return True


def code(u, n):
    word, place = 0, 1
    for _ in range(n):
        word += (u % 3) * place
        u = step(u)
        place *= 3
    return word


def ray_cutoff(word, n):
    """Smallest positive u satisfying every affine prefix inequality for word."""
    gain = power = 1
    loss, threshold = 0, 1
    for _ in range(n):
        word, digit = divmod(word, 3)
        factor = 4 if digit == 0 else 2
        deficit = (0, 2, 1)[digit]
        loss = factor * loss + deficit * power
        gain *= factor
        power *= 3
        if gain <= power:
            return None
        threshold = max(threshold, (loss + gain - power - 1) // (gain - power))
    return threshold


def ballot_table(n):
    counts = [1]
    for j in range(1, n + 1):
        new = [0] * (j + 1)
        for zeros, ways in enumerate(counts):
            if 2 ** (j + zeros) > 3 ** j:
                new[zeros] += 2 * ways
            if 2 ** (j + zeros + 1) > 3 ** j:
                new[zeros + 1] += ways
        counts = new
    return counts


def count_through(n, maximum):
    """Count all positive starts through maximum via the exact ray in each residue."""
    modulus = 3 ** n
    total = 0
    for residue in range(modulus):
        threshold = ray_cutoff(code(residue, n), n)
        if threshold is not None:
            first = threshold + (residue - threshold) % modulus
            if first <= maximum:
                total += 1 + (maximum - first) // modulus
    return total


def int_root_threshold(n):
    """Least k for which 2^(n+k) > 3^n, using only integers."""
    return (3 ** n).bit_length() - n


if __name__ == "__main__":
    for n in (1, 2, 5, 10, 20, 50, 100, 250):
        d = sum(ballot_table(n))
        k = int_root_threshold(n)
        total = sum(comb(n, z) * 2 ** (n-z) for z in range(k, n + 1))
        assert total <= n * d <= n * total
        print("n", n, "D_n", d, "density", float(Fraction(d, 3 ** n)))
    checks = 0
    for n in range(10):
        modulus = 3 ** n
        expected = sum(ballot_table(n))
        assert len({code(u, n) for u in range(modulus)}) == modulus
        assert sum(ray_cutoff(w, n) is not None for w in range(modulus)) == expected
        for a in (1, 2, 5):
            base = 2 * 4 ** n + 11
            assert sum(survives(base + a*i, n) for i in range(modulus)) == expected
            checks += modulus
        for maximum in (173, 2143):
            assert count_through(n, maximum) == sum(survives(u, n) for u in range(1, maximum+1))
    endpoint, survival = [1], [1]
    for n in range(1, 101):
        k = int_root_threshold(n)
        endpoint.append(sum(comb(n, z) * 2 ** (n-z) for z in range(k, n + 1)))
        convolution = sum(endpoint[j] * survival[n-j] for j in range(1, n+1))
        count, remainder = divmod(convolution, n)
        assert not remainder and count == sum(ballot_table(n))
        survival.append(count)
    print("Independent generating-function recurrence agrees through n=100")
    q = log2(3/2)
    rate = exp(-q * log(3*q) - (1-q) * log(3*(1-q)/2))
    print("Exhaustive starts in three large progressions:", checks)
    print("Verified exact small-start queries:", 20)
    print("Critical zero frequency:", q, "limiting nth root of the density:", rate)
