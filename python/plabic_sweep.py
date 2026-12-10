"""Compute Postnikov's decorated permutation by alternating paths.

Black vertices 0,...,boundary-1 are listed in clockwise order. The remaining
black vertices and all white vertices are interior. Rows list the black
neighbors of each white vertex. Normal use requires no matching as input.
"""

import argparse
from collections import deque
from itertools import permutations


def initial_matching(rows, boundary, interior):
    """Greedily saturate interior black vertices, then process boundary labels."""
    neighbors = [[] for _ in range(boundary + interior)]
    for white, row in enumerate(rows):
        for black in set(row):
            if not 0 <= black < len(neighbors):
                raise ValueError("A neighbor lies outside the black vertex set")
            neighbors[black].append(white)
    # owner[w] is the black vertex currently assigned to white w.
    owner = [None] * len(rows)
    for start in [*range(boundary, boundary + interior), *range(boundary)]:
        queue = deque([start])
        predecessor = {start: None}
        visited_white = set()
        endpoint = None
        while queue and endpoint is None:
            black = queue.popleft()
            for white in neighbors[black]:
                if white in visited_white:
                    continue
                visited_white.add(white)
                next_black = owner[white]
                if next_black is None:
                    endpoint = (black, white)
                    break
                if next_black not in predecessor:
                    predecessor[next_black] = (black, white)
                    queue.append(next_black)
        if endpoint is None:
            if start >= boundary:
                raise ValueError("Some interior black vertex cannot be covered")
            continue
        while endpoint is not None:
            black, white = endpoint
            owner[white] = black
            endpoint = predecessor[black]
    if None in owner:
        raise ValueError("Some white vertex cannot be covered")
    return owner


def decorated_permutation(rows, boundary, interior):
    """Return (image, fixed-point color) in boundary order, and all necklace bases."""
    if boundary < 0 or interior < 0:
        raise ValueError("Vertex counts must be nonnegative")
    rows = [tuple(dict.fromkeys(row)) for row in rows]
    owner = initial_matching(rows, boundary, interior)
    arrows, necklace = [], []
    for start in range(boundary):
        white_at = {black: white for white, black in enumerate(owner)}
        necklace.append(frozenset(black for black in owner if black < boundary))
        if start not in white_at:
            arrows.append((start, "black"))
            continue
        # A directed black-to-black step uses the white assigned to its tail.
        queue = deque([start])
        predecessor = {start: None}
        exits = []
        while queue:
            black = queue.popleft()
            white = white_at[black]
            for next_black in rows[white]:
                if next_black in predecessor:
                    continue
                predecessor[next_black] = (black, white)
                if next_black in white_at:
                    queue.append(next_black)
                else:
                    exits.append(next_black)
        if not exits:
            arrows.append((start, "white"))
            continue
        end = min(exits, key=lambda b: (b - start) % boundary)
        arrows.append((end, None))
        black = end
        while black != start:
            previous, white = predecessor[black]
            owner[white] = black
            black = previous
    return arrows, necklace


def check_graph(rows, boundary, interior):
    """Independent oracle enumerating all injections and cyclic lex minima."""
    used = set(range(boundary, boundary + interior))
    supports = set()
    for match in permutations(range(boundary + interior), len(rows)):
        if used.issubset(match) and all(b in row for b, row in zip(match, rows)):
            supports.add(frozenset(b for b in match if b < boundary))
    if not supports:
        try:
            decorated_permutation(rows, boundary, interior)
        except ValueError:
            return False
        raise AssertionError("The algorithm accepted an infeasible graph")
    arrows, necklace = decorated_permutation(rows, boundary, interior)
    expected = [
        min(supports, key=lambda s: sorted((b - i) % boundary for b in s))
        for i in range(boundary)
    ]
    assert necklace == expected
    for i, arrow in enumerate(arrows):
        old = expected[i]
        new = expected[(i + 1) % boundary]
        if new == old:
            assert arrow == (i, "white" if i in old else "black")
        else:
            assert old - new == {i} and new - old == {arrow[0]} and arrow[1] is None
    assert sorted(end for end, _ in arrows) == list(range(boundary))
    return True


def self_test():
    cases = feasible = 0
    for boundary, interior, white_count in [
        (0, 0, 0),
        (0, 2, 2),
        (3, 1, 2),
        (4, 1, 3),
        (3, 2, 3),
    ]:
        black_count = boundary + interior
        for mask in range(1 << (white_count * black_count)):
            rows = [
                [b for b in range(black_count) if mask >> (w * black_count + b) & 1]
                for w in range(white_count)
            ]
            feasible += check_graph(rows, boundary, interior)
            cases += 1
    print(
        f"Checked all {cases} incidence matrices in the five specified sizes; "
        f"{feasible} have a valid matching."
    )


def example():
    # A two-edge internal digon replaces part of the first leg. The last two
    # boundary vertices exhibit the two different fixed-point decorations.
    rows = [[1, 2, 6], [3], [4, 5], [0, 6, 6]]
    arrows, necklace = decorated_permutation(rows, 5, 2)
    assert arrows == [(1, None), (2, None), (0, None), (3, "white"), (4, "black")]
    assert check_graph(rows, 5, 2)
    print("Boundary labels start at 1 in this example.")
    for i, ((j, color), basis) in enumerate(zip(arrows, necklace)):
        print(i + 1, "->", j + 1, color or "", sorted(b + 1 for b in basis))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    example()
    if args.self_test:
        self_test()
