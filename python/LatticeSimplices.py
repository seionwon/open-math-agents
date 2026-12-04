"""Count lattice d-simplices of fixed normalized volume, up to integral affine equivalence.

The coordinate characters form a generating zero-sum multiset in the dual group.
For each abstract finite abelian group, apply Burnside to its automorphism group.
Dynamic programming counts multisets fixed by one automorphism. Exact counts of
supports generating a particular invariant subgroup are recovered by subtraction.
The algorithm is intended for small fixed volume and varying dimension.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
from math import factorial


def partitions(total: int, lower: int = 1):
    if total == 0:
        yield ()
    for first in range(lower, total + 1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def abelian_groups(order: int):
    factors = []
    rest = order
    p = 2
    while p * p <= rest:
        power = 0
        while rest % p == 0:
            power += 1
            rest //= p
        if power:
            factors.append([tuple(p ** e for e in part) for part in partitions(power)])
        p += 1
    if rest > 1:
        factors.append([(rest,)])
    for choices in product(*factors):
        yield tuple(modulus for choice in choices for modulus in choice)


class AbelianGroup:
    def __init__(self, moduli):
        self.moduli = moduli
        elements = list(product(*(range(m) for m in moduli)))
        self.elements = elements
        self.order = len(elements)
        self.indices = {x: i for i, x in enumerate(elements)}
        self.add = [[self.indices[tuple((a+b) % m for a,b,m in zip(x,y,moduli))]
                     for y in elements] for x in elements]
        self.multiples = []
        for x in range(self.order):
            cycle = [0]
            y = x
            while y:
                cycle.append(y)
                y = self.add[y][x]
            self.multiples.append(tuple(cycle))

    def span(self, generators):
        result = frozenset([0])
        for x in generators:
            if x not in result:
                result = frozenset(self.add[y][z] for y in result for z in self.multiples[x])
        return result

    def subgroups(self):
        empty = frozenset([0])
        seen = {empty}
        queue = [empty]
        while queue:
            current = queue.pop()
            for x in range(1,self.order):
                if x in current:
                    continue
                enlarged = frozenset(self.add[y][z] for y in current for z in self.multiples[x])
                if enlarged not in seen:
                    queue.append(enlarged)
                    seen.add(enlarged)
        return sorted(seen, key=lambda s:(len(s), sorted(s)))

    def automorphisms(self):
        # An injective image preserves the order of each cyclic basis vector.
        images = [[x for x in range(self.order) if len(self.multiples[x]) == m]
                  for m in self.moduli]
        for basis in product(*images):
            if len(self.span(basis)) != self.order:
                continue
            mapping = []
            for coords in self.elements:
                image = 0
                for c,b in zip(coords,basis):
                    image = self.add[image][self.multiples[b][c]]
                mapping.append(image)
            yield tuple(mapping)

    def cycles(self, mapping):
        remaining = set(range(self.order))
        while remaining:
            x = min(remaining)
            orbit = []
            while x in remaining:
                orbit.append(x)
                remaining.remove(x)
                x = mapping[x]
            total = 0
            for y in orbit:
                total = self.add[total][y]
            yield frozenset(orbit), len(orbit), total

    def fixed_balanced(self, cycles, subgroup, slots):
        # Coefficient of z^slots e_0 in the group-ring product over cycles.
        counts = [[0] * self.order for _ in range(slots + 1)]
        counts[0][0] = 1
        for orbit, length, weight in cycles:
            if not orbit <= subgroup:
                continue
            for degree in range(length, slots + 1):
                for residue, previous in enumerate(counts[degree-length]):
                    counts[degree][self.add[residue][weight]] += previous
        return [row[0] for row in counts]

    def simplex_counts(self, max_dim):
        subgroups = self.subgroups()
        slots = max_dim+1
        burnside = [0] * (slots+1)
        aut_count = 0
        for alpha in self.automorphisms():
            aut_count += 1
            cycles = list(self.cycles(alpha))
            exact = {}
            for subgroup in subgroups:
                if any(alpha[x] not in subgroup for x in subgroup):
                    continue
                fixed = self.fixed_balanced(cycles,subgroup,slots)
                for smaller, row in exact.items():
                    if smaller < subgroup:
                        fixed = [a-b for a,b in zip(fixed,row)]
                exact[subgroup] = fixed
            burnside = [a+b for a,b in zip(burnside,exact[subgroups[-1]])]
        if any(x % aut_count for x in burnside):
            raise ArithmeticError('Burnside sum was not divisible by the automorphism count')
        return [count//aut_count for count in burnside[1:]], aut_count


def counts_for_volume(volume, max_dim):
    result = [0] * (max_dim+1)
    coefficient = Fraction(0)
    for moduli in abelian_groups(volume):
        group = AbelianGroup(moduli)
        counts, autos = group.simplex_counts(max_dim)
        result = [a+b for a,b in zip(result,counts)]
        coefficient += Fraction(1,factorial(volume)*autos)
    return result, coefficient


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('volume',type=int)
    parser.add_argument('max_dimension',type=int)
    args = parser.parse_args()
    if args.volume < 1 or args.max_dimension < 0:
        parser.error('volume must be positive and dimension must be nonnegative')
    counts, coefficient = counts_for_volume(args.volume,args.max_dimension)
    print('dimension,classes')
    for d, count in enumerate(counts):
        print(f'{d},{count}')
    print(f'leading coefficient of d^{args.volume-1} = {coefficient}')
