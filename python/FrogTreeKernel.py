"""Rooted tree frog gathering: linear height-three classifier and matching kernel."""
from argparse import ArgumentParser
from collections import Counter, deque
from functools import cache
from itertools import combinations


def rooted(tree, target):
    parent = [-1] * len(tree)
    depth = [0] * len(tree)
    parent[target] = target
    order = [target]
    children = [[] for _ in tree]
    for u in order:
        for v in tree[u]:
            if parent[v] == -1:
                parent[v] = u
                depth[v] = depth[u] + 1
                children[u].append(v)
                order.append(v)
    if len(order) != len(tree) or sum(map(len, tree)) != 2 * (len(tree)-1):
        raise ValueError('a connected undirected tree is required')
    return parent, depth, children, order


def height_three_moves(tree, target):
    """Return a winning list of moves or None. The target must have eccentricity <=3."""
    _, depth, children, _ = rooted(tree, target)
    if max(depth) > 3:
        raise ValueError('target eccentricity exceeds three')
    moves = []
    for u in children[target]:
        groups = {v: children[v].copy() for v in children[u]}
        zeros = [v for v, leaves in groups.items() if not leaves]
        threes = [v for v, leaves in groups.items() if len(leaves) == 3]
        if any(len(leaves) > 3 for leaves in groups.values()) or len(zeros) > 1 or len(threes) > len(zeros):
            return None
        if threes:
            z = zeros[0]
            leaf = groups[threes[0]].pop()
            moves.extend([(z, u), (u, leaf), (leaf, target)])
            del groups[z]
        elif zeros:
            z = zeros[0]
            moves.extend([(u, z), (z, target)])
            del groups[z]
        else:
            moves.append((u, target))
        for v, leaves in groups.items():
            if len(leaves) == 1:
                moves.extend([(leaves[0], v), (v, target)])
            else:
                assert len(leaves) == 2
                x, y = leaves
                moves.extend([(v, x), (x, y), (y, target)])
    return moves



def height_three_count(tree, target):
    """Count all chronological winning words, with the initial vertex labels fixed."""
    from fractions import Fraction
    from math import factorial
    _, depth, children, _ = rooted(tree, target)
    if max(depth) > 3:
        raise ValueError('target eccentricity exceeds three')
    result = Fraction(factorial(len(tree)-1))
    for u in children[target]:
        counts = Counter(len(children[v]) for v in children[u])
        z, a, b, c = (counts[q] for q in range(4))
        if any(q > 3 for q in counts) or z > 1 or c > z:
            return 0
        basic = Fraction(1, 2**a * 3**b)
        if z == 0:
            factor = Fraction(3+a, 3)
        elif c == 0:
            factor = Fraction(1+b, 2)
        else:
            factor = Fraction(1, 6)
        result *= basic * factor
    assert result.denominator == 1
    return result.numerator


def exact_word_count(tree, target):
    """Count winning ordered plays directly from the rules, for independent tests."""
    n = len(tree)
    dist = [rooted(tree, v)[1] for v in range(n)]

    @cache
    def count(state):
        if state[target] == n:
            return 1
        total = 0
        for u, k in enumerate(state):
            if u == target or not k:
                continue
            for v, occupied in enumerate(state):
                if occupied and dist[u][v] == k:
                    other = list(state)
                    other[u], other[v] = 0, other[v]+k
                    total += count(tuple(other))
        return total
    return count((1,)*n)


def forest_matching(parent, order, target):
    used = set()
    edges = []
    for v in reversed(order):
        u = parent[v]
        if v != target and u != target and v not in used and u not in used:
            edges.append((u, v))
            used.update((u, v))
    return edges


def reduce_tree(tree, target):
    """Return (reduced tree, old labels) or None if the capacity obstruction proves NO.

    Target becomes vertex zero. Omitted leaves can each jump straight to the target.
    """
    parent, depth, children, order = rooted(tree, target)
    mu = len(forest_matching(parent, order, target))
    far = Counter(h for h in depth if h >= 2)
    p = sum(far.values())
    slots, capacity = min(mu, p), 0
    for h in range(max(depth), 1, -1):
        take = min(slots, far[h])
        capacity += h * take
        slots -= take
    if p > capacity:
        return None
    leaves = [v for v in children[target] if not children[v]]
    discarded = set(leaves[capacity-p:])
    kept = [v for v in order if v not in discarded]
    index = {v: i for i, v in enumerate(kept)}
    reduced = [[index[w] for w in tree[v] if w in index] for v in kept]
    assert len(kept) <= 1 + p + capacity <= 1 + 2*mu*(2*mu+1)
    return reduced, kept


def replay(tree, target, moves):
    distances = [rooted(tree, v)[1] for v in range(len(tree))]
    mass = [1] * len(tree)
    for u, v in moves:
        if not (mass[u] > 0 and mass[v] > 0 and distances[u][v] == mass[u]):
            return False
        mass[v] += mass[u]
        mass[u] = 0
    return mass[target] == len(tree) and len(moves) == len(tree)-1


def exact_partition(tree, target):
    """Independent general solver via possible last moves and a disjoint final cover."""
    n = len(tree)
    dist = [rooted(tree, v)[1] for v in range(n)]
    e = max(dist[target])
    shells = [[sum(1 << v for v in range(n) if dist[u][v] == size)
               for size in range(e+1)] for u in range(n)]

    def bits(mask):
        while mask:
            low = mask & -mask
            yield low.bit_length()-1
            mask ^= low

    @cache
    def possible(mask):
        if mask.bit_count() == 1:
            return mask
        land = 0
        anchor = mask & -mask
        part = (mask-1) & mask
        while part:
            if part & anchor:
                other = mask ^ part
                left, right = possible(part), possible(other)
                for u in bits(left):
                    land |= right & shells[u][part.bit_count()]
                for v in bits(right):
                    land |= left & shells[v][other.bit_count()]
            part = (part-1) & mask
        return land

    cover = [[] for _ in tree]
    available = [v for v in range(n) if v != target]
    for size in range(1, e+1):
        for block in combinations(available, size):
            mask = sum(1 << v for v in block)
            if possible(mask) & shells[target][size]:
                for v in block:
                    cover[v].append(mask)

    @cache
    def accepts(todo):
        if not todo:
            return True
        first = (todo & -todo).bit_length()-1
        return any(mask & todo == mask and accepts(todo ^ mask) for mask in cover[first])

    return accepts(((1 << n)-1) ^ (1 << target))


def exact_play(tree, target):
    """Independent direct search on frog-count vectors (tiny examples)."""
    n = len(tree)
    dist = [rooted(tree, v)[1] for v in range(n)]
    queue = deque([(1,)*n])
    seen = set(queue)
    while queue:
        mass = queue.popleft()
        if mass[target] == n:
            return True
        for u in range(n):
            if u == target or not mass[u]:
                continue
            for v in range(n):
                if mass[v] and dist[u][v] == mass[u]:
                    other = list(mass)
                    other[v] += other[u]
                    other[u] = 0
                    state = tuple(other)
                    if state not in seen:
                        seen.add(state)
                        queue.append(state)
    return False


def rooted_shapes(limit):
    """Generate one representative of every unlabeled rooted tree up to limit."""
    shapes, sizes = [], []

    def blocks(rem, lower):
        if not rem:
            yield ()
            return
        for i in range(lower, len(shapes)):
            if sizes[i] > rem:
                break
            for rest in blocks(rem-sizes[i], i):
                yield (i,) + rest
    for size in range(1, limit+1):
        new = list(blocks(size-1, 0))
        for shape in new:
            tree = [[]]

            def add(u, children):
                for idx in children:
                    v = len(tree)
                    tree.append([u])
                    tree[u].append(v)
                    add(v, shapes[idx])
            add(0, shape)
            yield tree
        shapes.extend(new)
        sizes.extend([size]*len(new))


def run_checks(limit):
    counts = Counter()
    orders = Counter()
    for tree in rooted_shapes(limit):
        n = len(tree)
        orders[n] += 1
        expected = exact_partition(tree, 0)
        counts['rooted trees'] += 1
        if n <= 8:
            assert exact_play(tree, 0) == expected
            counts['direct game searches'] += 1
        if max(rooted(tree, 0)[1]) <= 3:
            moves = height_three_moves(tree, 0)
            assert (moves is not None) == expected
            counts['height at most three'] += 1
            words = height_three_count(tree, 0)
            assert (words > 0) == expected
            if n <= 9:
                assert exact_word_count(tree, 0) == words
                counts['exact word counts'] += 1
            if moves is not None:
                assert replay(tree, 0, moves)
                counts['witnesses replayed'] += 1
        reduced = reduce_tree(tree, 0)
        if reduced is None:
            assert not expected
            counts['capacity rejections'] += 1
        elif len(reduced[0]) < n:
            assert exact_partition(reduced[0], 0) == expected
            counts['strict reductions'] += 1
    print(dict(sorted(orders.items())))
    print(dict(counts))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check', type=int, default=9, help='maximum order for exhaustive verification')
    run_checks(parser.parse_args().check)
