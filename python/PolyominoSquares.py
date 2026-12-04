"""Exact counts of fixed polyominoes by area, filled 2-by-2 squares and holes.

Redelmeier's ordered-frontier enumeration grows each fixed shape once. The
lexicographically least cell is fixed at (0,0); rotations stay distinct.
Run e.g. python3 PolyominoSquares.py 10. Each output row gives the area,
the count of filled squares, and the two population counts.
"""
from collections import Counter
import sys

NEIGHBORS = ((1, 0), (-1, 0), (0, 1), (0, -1))
CORNERS = ((0, 0), (1, 0), (0, 1), (1, 1))


def distribution(max_area):
    if not isinstance(max_area, int) or max_area < 1:
        raise ValueError("max_area must be a positive integer")
    all_shapes = [Counter() for _ in range(max_area + 1)]
    hole_free = [Counter() for _ in range(max_area + 1)]
    shape = {(0, 0)}
    vertices = Counter(CORNERS)

    def record(squares, euler):
        n = len(shape)
        all_shapes[n][squares] += 1
        # The connected union of closed unit cells has 1 - euler bounded
        # complementary regions. Vacant cells use four-neighbor connectivity.
        if euler == 1:
            hole_free[n][squares] += 1

    def grow(frontier, forbidden, squares, euler):
        record(squares, euler)
        if len(shape) == max_area:
            return
        frontier = frontier.copy()
        forbidden = forbidden.copy()
        while frontier:
            p = frontier.pop()
            x, y = p
            neighbors = [(x + dx, y + dy) for dx, dy in NEIGHBORS]
            joined = sum(n in shape for n in neighbors)
            added_squares = sum(
                (x + dx, y) in shape and (x, y + dy) in shape and
                (x + dx, y + dy) in shape
                for dx in (-1, 1) for dy in (-1, 1)
            )
            corners = [(x + dx, y + dy) for dx, dy in CORNERS]
            new_vertices = sum(v not in vertices for v in corners)
            shape.add(p)
            vertices.update(corners)
            added = [n for n in neighbors if n > (0, 0) and n not in shape
                     and n not in forbidden and n not in frontier]
            grow(frontier + added, forbidden, squares + added_squares,
                 euler + new_vertices - (4 - joined) + 1)
            shape.remove(p)
            for v in corners:
                vertices[v] -= 1
                if not vertices[v]:
                    del vertices[v]
            forbidden.add(p)

    grow([(1, 0), (0, 1)], set(), 0, 1)
    return all_shapes, hole_free


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 PolyominoSquares.py MAX_AREA")
    all_counts, hole_free_counts = distribution(int(sys.argv[1]))
    print("area,filled_squares,all_shapes,hole_free_shapes")
    for n in range(1, len(all_counts)):
        for t, count in sorted(all_counts[n].items()):
            print(f"{n},{t},{count},{hole_free_counts[n][t]}")
