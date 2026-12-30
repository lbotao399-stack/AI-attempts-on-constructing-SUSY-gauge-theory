"""Independent combinatorial checks for joint_rate.md, with Q8 transport.

These exercise the finite constructions only. They do not certify a real
integral or an asymptotic rate.
"""
from itertools import combinations, product
from pathlib import Path
import random
import runpy
import unittest


ops = runpy.run_path(str(Path(__file__).with_name("test_wilson.py")))
shift, face_row, word, times, inv = [ops[k] for k in ("shift", "face_row", "word", "times", "inv")]
AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def blocks(edges):
    groups = [{a} for a in AXES]
    for i, j in edges:
        rest = [g for g in groups if i not in g and j not in g]
        together = [g for g in groups if i in g or j in g]
        groups = rest + [set.union(*together)]
    return tuple(sorted(tuple(sorted(g)) for g in groups if len(g) > 1))


TREES = tuple(t for t in combinations(PLANES, 3) if blocks(t) == ((0, 1, 2, 3),))


def height(tree, root):
    a = {root: (0, None)}
    while len(a) < 4:
        for i, j in tree:
            if (i in a) ^ (j in a):
                r, q = (i, j) if i in a else (j, i)
                a[q] = (a[r][0] + 1, r)
    return a


def connect(n, sites, edges):
    # Extend the specified primary edges to one spanning site tree.
    comp = {x: x for x in sites}

    def find(x):
        while x != comp[x]:
            comp[x] = comp[comp[x]]
            x = comp[x]
        return x

    def insert(x, a):
        r, t = find(x), find(shift(x, a, n, 1))
        if r == t:
            return False
        comp[t] = r
        return True

    for x, a in edges:
        if not insert(x, a):
            raise ValueError("primary cycle")
    return {(x, a) for x in sites for a in AXES if insert(x, a)}


def construction(n, counts, case):
    # counts are the exact integer slab heights, one in [0,n] per plane.
    rng = random.Random(sum(counts))
    cube = list(product(range(n), repeat=4))
    orders = [blocks([p for p, k in zip(PLANES, counts) if k > x]) for x in range(n)]
    layers = sorted({0, n, *counts})
    border = {a for a in layers if a < n} | {a-1 for a in layers if a > 0}

    def interior(x):
        return x[0] not in border

    def predecessor(x, a):
        u = shift(x, a, n, -1)
        return (u, a) if x[a] and interior(u) else None

    primary = set()
    extra = {}
    for x in cube:
        if not interior(x):
            continue
        gs = orders[x[0]]
        edge = predecessor(x, gs[0][0] if gs else 0)
        if edge:
            primary.add(edge)
        for g in gs[1:]:
            e = predecessor(x, g[0])
            if e:
                extra[e] = (x, g)

    added = connect(n, cube, primary)
    pinned = primary | added
    case.assertEqual(len(pinned), n**4-1)
    freeze = {x for x, _ in added} | {shift(x, a, n, 1) for x, a in added}
    extra = {e: h for e, h in extra.items() if h[0] not in freeze}
    case.assertFalse(set(extra) & pinned)
    case.assertEqual(len(extra), len(set(extra.values())))

    def unit():
        return rng.choice((-4, -3, -2, -1, 1, 2, 3, 4))

    frames = {h: unit() for h in extra.values()}
    links = {(x, a): unit() for x in cube for a in AXES}
    live, small, rotated = set(), set(), {}
    for (x, a), seed in links.items():
        y = shift(x, a, n, 1)
        side = x if interior(x) else y
        gs = orders[side[0]] if interior(side) else []
        g = next((s for s in gs if a in s), ())
        u, v = frames.get((x, g), 1), frames.get((y, g), 1)
        e = (x, a)
        if e in pinned:
            case.assertEqual((u, v), (1, 1))
        elif e in extra:
            case.assertEqual(extra[e], (y, g))
        elif g or not interior(side):
            small.add(e)
        else:
            live.add(e)
        # Set small logarithms to zero. Leave the large isolated links arbitrary.
        rotated[e] = unit() if e in live else times(times(u, seed), inv(v))
    case.assertEqual(len(live)+len(small)+len(extra), 3*n**4+1)
    # Recover frame coordinates from incoming links in triangular order.
    known = {}
    for e in sorted(extra, key=lambda a: sum(a[0])):
        x, a = e
        y, g = extra[e]
        u = known.get((x, g), 1)
        v = times(inv(rotated[e]), times(u, links[e]))
        case.assertEqual(frames[y, g], v)
        known[y, g] = v

    for x in cube:
        for (a, b), k in zip(PLANES, counts):
            if x[0] >= k:
                continue
            g = next(g for g in orders[x[0]] if a in g)
            case.assertIn(b, g)
            u = frames.get((x, g), 1)
            row = face_row(x, a, b, n)
            case.assertFalse(any(e in live for e, _ in row))
            case.assertEqual(word(row, rotated), times(times(u, word(row, links)), inv(u)))
    return len(small), len(extra)


class JointRate(unittest.TestCase):
    def test_tree_weights_all_six_coordinates(self):
        self.assertEqual(len(TREES), 16)
        for w in product(range(4), repeat=6):
            height_map = dict(zip(PLANES, w))
            optimum = max(sum(height_map[e] for e in t) for t in TREES)
            total = sum(sum(len(c)-1 for c in blocks([e for e in PLANES if height_map[e] > k]))
                        for k in range(3))
            self.assertEqual(optimum, total)

    def test_every_direction_tree_and_root(self):
        n = 3
        for tree in TREES:
            for root in AXES:
                rank, rows = {}, {}
                for x in product(range(n), repeat=4):
                    for b, (d, a) in height(tree, root).items():
                        if a is None or x[a] == 0:
                            continue
                        v = shift(x, b, n, -1)
                        pivot = (v, b)
                        rank[pivot] = (d, x[a])
                        rows[pivot] = face_row(shift(v, a, n, -1), min(a, b), max(a, b), n)
                self.assertEqual(len(rank), 3*(n**4-n**3))
                for p in rank:
                    self.assertEqual(sum(e == p for e, _ in rows[p]), 1)
                    self.assertTrue(all(rank[e] < rank[p] for e, _ in rows[p] if e in rank and e != p))

    def test_disconnected_components_and_boundaries(self):
        for n in (5, 8):
            for p, q in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
                w = [n if plane in (p, q) else 0 for plane in PLANES]
                small, extra = construction(n, w, self)
                self.assertGreater(extra, 0)
                self.assertEqual(small+extra, 3*n**4+1)
                self.assertLessEqual(abs(small-2*n**4), 8*n**3)
        for n, w in [(6, [6]*6), (7, [7, 3, 0, 1, 0, 5]), (8, [1, 8, 3, 2, 8, 0]),
                     (10, [10, 1, 0, 0, 1, 9]), (5, [0]*6)]:
            small, _ = construction(n, w, self)
            if min(w) == n:
                self.assertEqual(small, 3*n**4+1)
            if max(w) == 0:
                self.assertLessEqual(small, 8*n**3)


if __name__ == "__main__":
    unittest.main()
