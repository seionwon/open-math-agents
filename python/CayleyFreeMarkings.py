"""Check marked balls of the fixed free group F(a,b) against the free-tree count."""
from argparse import ArgumentParser


def reduced_product(left, right):
    word = list(left)
    for s in right:
        if word and word[-1] == -s:
            word.pop()
        else:
            word.append(s)
    return tuple(word)


def edges_at_identity(d, n):
    """a, a^(jn) b a^(-jn) for j from 0 to d-2, and their inverses."""
    positive = [(1,)]
    positive.extend((1,)*(j*n) + (2,) + (-1,)*(j*n) for j in range(d-1))
    return positive + [tuple(-e for e in reversed(w)) for w in positive]


def check_ball(d, n, radius):
    if d < 2 or n < 1 or radius < 1:
        raise ValueError("use d>=2, n>=1 and radius>=1")
    marks = edges_at_identity(d, n)
    dist = {(): 0}
    frontier = [()]
    for depth in range(1, radius + 1):
        next_frontier = []
        for x in frontier:
            for s in marks:
                y = reduced_product(x, s)
                if y not in dist:
                    dist[y] = depth
                    next_frontier.append(y)
        frontier = next_frontier
    edges = sum(reduced_product(x, s) in dist for x in dist for s in marks[:d])
    tree_order = 1 + 2*d*sum((2*d-1)**j for j in range(radius))
    return len(dist), edges, len(dist) == tree_order and edges + 1 == len(dist)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="?", default=3)
    parser.add_argument("n", type=int, nargs="?", default=15)
    parser.add_argument("radius", type=int, nargs="?", default=3)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        for d in (3,4):
            for radius in (1,2,3,4):
                assert check_ball(d,4*radius+3,radius)[2]
        assert not check_ball(3,1,2)[2]
        print("Eight large-girth marked balls and one small-girth control verified.")
    print("vertices, undirected edges, tree ball:", *check_ball(args.d,args.n,args.radius))
