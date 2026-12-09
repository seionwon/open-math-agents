"""Exact certificates for the disjoint-minor chord-diagram bounds."""
from bisect import bisect_left
from itertools import combinations
from random import Random


def entries(chords):
    return [[int(a < u < b) + int(a < v < b) for u, v in chords] for a, b in chords]


def determinant(matrix):
    """Fraction-free elimination over Z for a square matrix."""
    a = [row.copy() for row in matrix]
    n = len(a)
    if n == 0:
        return 1
    denominator = sign = 1
    for i in range(n - 1):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            return 0
        if i != pivot:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                value = a[i][i] * a[j][k] - a[j][i] * a[i][k]
                quotient, remainder = divmod(value, denominator)
                assert remainder == 0
                a[j][k] = quotient
        denominator = a[i][i]
    return sign * a[-1][-1]


def largest_disjoint_minor(matrix):
    n = len(matrix)
    for size in range(n // 2, -1, -1):
        for rows in combinations(range(n), size):
            outside = [i for i in range(n) if i not in rows]
            for columns in combinations(outside, size):
                if determinant([[matrix[i][j] for j in columns] for i in rows]):
                    return rows, columns
    raise AssertionError("The empty determinant equals one")


def encode(chords):
    """A maximal pivot, the gap multiplicities, and one order per gap."""
    rows, columns = largest_disjoint_minor(entries(chords))
    anchor = set(rows + columns)
    positions = sorted(x for i in anchor for x in chords[i])
    index = {p: i for i, p in enumerate(positions)}
    pivot = tuple(sorted((index[chords[i][0]], index[chords[i][1]]) for i in anchor))
    gaps = len(positions) + 1
    tags = [[] for _ in range(gaps)]
    multiplicity = {}
    for i, (a, b) in enumerate(chords):
        if i in anchor:
            continue
        u, v = bisect_left(positions, a), bisect_left(positions, b)
        multiplicity[u, v] = multiplicity.get((u, v), 0) + 1
        tags[u].append((a, v))
        tags[v].append((b, u))
    orders = []
    for row in tags:
        blocks = []
        for _, tag in sorted(row):
            if not blocks or tag != blocks[-1]:
                blocks.append(tag)
        assert len(blocks) == len(set(blocks))
        orders.append(blocks)
    return pivot, multiplicity, orders


def decode(record):
    pivot, multiplicity, orders = record
    locations = {}
    anchor = []
    pos = 0
    for g, row in enumerate(orders):
        for h in row:
            count = multiplicity[min(g,h), max(g,h)] * (2 if h == g else 1)
            locations[g,h] = list(range(pos, pos+count))
            pos += count
        if g + 1 < len(orders):
            anchor.append(pos)
            pos += 1
    chords = [(anchor[i], anchor[j]) for i, j in pivot]
    for g, h in multiplicity:
        sites = locations[g,h]
        if g == h:
            chords.extend(zip(sites[::2],sites[1::2]))
        else:
            chords.extend(zip(sites,locations[h,g]))
    return tuple(sorted(chords))


def binary_rank(rows):
    basis = {}
    for value in rows:
        while value:
            bit = value.bit_length()-1
            if bit not in basis:
                basis[bit] = value
                break
            value ^= basis[bit]
    return len(basis)


def polygon_vertices(chords, twists):
    n = len(chords)
    if not n:
        return 1
    parents = list(range(2*n))
    def root(i):
        while i != parents[i]:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i
    def identify(i, j):
        parents[root(i % (2*n))] = root(j % (2*n))
    for i, (a, b) in enumerate(chords):
        if twists >> i & 1:
            identify(a,b)
            identify(a+1,b+1)
        else:
            identify(a,b+1)
            identify(a+1,b)
    return len({root(i) for i in range(2*n)})


def pairings(points):
    if not points:
        yield ()
        return
    a, *rest = points
    for i, b in enumerate(rest):
        for new in pairings(rest[:i]+rest[i+1:]):
            yield ((a,b),)+new


def check(chords):
    encoded = encode(chords)
    assert decode(encoded) == chords
    n = len(chords)
    rank = len(encoded[0])//2
    base = [sum((v % 2) << j for j, v in enumerate(row)) for row in entries(chords)]
    smallest = n
    for twists in range(1<<n):
        numerical = binary_rank([v ^ (twists & (1<<i)) for i,v in enumerate(base)])
        assert numerical == n+1-polygon_vertices(chords,twists)
        smallest = min(smallest,numerical)
    assert smallest <= 3*rank


if __name__ == '__main__':
    total = 0
    for n in range(6):
        for chords in pairings(list(range(2*n))):
            check(chords)
            total += 1
    print(f'All {total} pairings through five chords passed')
    rng = Random(338730)
    for n in (6,7,8):
        for _ in range(30):
            pos = list(range(2*n))
            rng.shuffle(pos)
            check(tuple(sorted(tuple(sorted(p)) for p in zip(pos[::2],pos[1::2]))))
    print('All 90 larger reproducible samples passed')
