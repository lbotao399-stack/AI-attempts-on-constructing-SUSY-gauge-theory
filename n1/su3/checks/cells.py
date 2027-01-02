"""Check descent and restriction of the gauge repair on small rectangular layouts."""
from collections import defaultdict
from itertools import product
import random


def contains(parent, child):
    return all(a <= c and d <= b for (a,b), (c,d) in zip(parent, child))


def split(p, others):
    axes = []
    for i, (a,b) in enumerate(p):
        if a == b:
            axes.append([(a,b)])
            continue
        cuts = sorted({a,b} | {x for q in others for x in q[i] if a < x < b})
        axes.append(list(zip(cuts, cuts[1:])))
    yield from product(*axes)


def facets(p):
    for i, (a,b) in enumerate(p):
        if a < b:
            for h in [a,b]:
                yield p[:i]+((h,h),)+p[i+1:]


def grid(p, interior=False):
    def points(a, b):
        if a == b:
            return [2*a]
        return range(2*a + int(interior), 2*b + 1-int(interior))
    yield from product(*(points(*axis) for axis in p))


def trial(parents, rng):
    closed = set().union(*(set(grid(p)) for p in parents))
    assigned = {}
    cells = set()
    while parents:
        ranked = sorted(parents)
        rng.shuffle(ranked)
        kept = set()
        at_vertex = defaultdict(set)
        vertices = {p: list(product(*(range(a,b+1) for a,b in p))) for p in ranked}
        for i, p in enumerate(ranked):
            for x in vertices[p]:
                at_vertex[x].add(i)
        for i, p in enumerate(ranked):
            # Two closed integer boxes meeting at all share an integer site.
            neighbors = set().union(*(at_vertex[x] for x in vertices[p]))
            for piece in split(p, [ranked[k] for k in neighbors]):
                if not any(contains(ranked[k],piece) for k in neighbors if k < i):
                    kept.add(piece)
        for piece in kept:
            for v in grid(piece, interior=True):
                assert v not in assigned
                assigned[v] = piece
        cells.update(kept)
        parents = {f for x in kept for f in facets(x)}
    assert closed == set(assigned)
    for p in cells:
        for v in grid(p):
            assert contains(p, assigned[v])
    return len(cells), len(closed)


def main():
    rng = random.Random(731)
    count = points = 0
    for d in [2, 3, 4]:
        left = ((0, 2),) + ((0, 4),)*(d-1)
        wide = ((1, 4),) + ((0, 4),)*(d-1)
        end = ((3, 5),) + ((1, 3),)*(d-1)
        # The last parent meets the wide one but never the left one.
        for i in range(3):
            c, v = trial({left, wide, end}, rng)
            count += c
            points += v
        for i in range(4):
            boxes = {tuple(tuple(sorted(rng.sample(range(4), 2))) for _ in range(d))
                     for _ in range(4)}
            c, v = trial(boxes, rng)
            count += c
            points += v
    print(f"{count} repair cells, {points} sites and elementary centers, unique ownership and subordinate closures")


if __name__ == "__main__":
    main()
