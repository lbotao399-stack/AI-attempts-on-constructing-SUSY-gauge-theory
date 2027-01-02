"""Ternary routes, simultaneous vacant segments and signed incidence checks."""
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from means import route


def visited(site, side, path):
    exits = [set() for _ in range(4)]
    for base, i, length, place in path:
        if any(base[k] for k in range(4) if k != i):
            continue
        assert i in (0, 3)
        first, last = sorted([base[i], base[i] + length])
        third = side // 3
        while third:
            lo = side - 3 * third + (i == 0) * third
            if max(first, lo) < min(last, lo + third):
                exits[i].add(third)
                assert site[i] >= side - 3 * third
                assert (site[i] // third) % 3 == (1 if i == 0 else 0)
            third //= 3
    assert all(len(s) <= 1 for s in exits)
    return tuple(map(frozenset, exits))


def geometry():
    count = 0
    for side in (3, 9, 27):
        types = set()
        for site in product(range(side), repeat=4):
            path = route(site, side, 0)
            exits = visited(site, side, path)
            types.add(exits)
            count += 1
            if side <= 9:
                rev = []
                for base, i, length, place in reversed(path):
                    end = list(base)
                    end[i] += length
                    rev.append((tuple(end), i, -length, place))
                assert visited(site, side, rev) == exits
                # All subwords, including segments with both endpoints internal.
                for k in range(len(path)):
                    assert all(a <= b for a, b in
                               zip(visited(site, side, path[k:k+4]), exits))
        if side == 27:
            for t, u in product(types, repeat=2):
                for i in (0, 3):
                    assert {9, 3, 1} - (t[i] | u[i])
    return count


def compose(g, h):
    return tuple(g[i] for i in h)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def exposed():
    # The first segment is shared and may be correlated with the short loop.
    # A Borel test may see it at a vertex internal to the long edge.
    group = tuple(permutations(range(3)))
    before, after = Counter(), Counter()
    for p, vacancy, u in product(group, repeat=3):
        g = compose(p, compose(vacancy, u))
        before[g, p, compose(g, inverse(u))] += 1
    for g, p, u in product(group, repeat=3):
        after[g, p, compose(g, inverse(u))] += 1
    assert before == after


def conv(a, b):
    ans = []
    for i in range(len(a)):
        total = 0
        j = i
        while True:
            total += a[j] * b[i ^ j]
            if j == 0:
                break
            j = (j-1) & i
        ans.append(total)
    return ans


def masks():
    for n in range(1, 7):
        e = [1]+[0]*(2**n-1)
        c = [1]+[Q((i*3)%7-3, 5) for i in range(1, 2**n)]
        y = [1]+[Q((i*7)%11-4, 3) for i in range(1, 2**n)]
        v, term = e.copy(), e
        for _ in range(n):
            term = conv(term, [a-b for a,b in zip(e,c)])
            v = [a+b for a,b in zip(v,term)]
        assert conv(v,c) == e
        assert conv(c, conv(v,y)) == y
        # Nonconstant masks on the entire subset, including used-up slots.
        assert conv(c, [a*Q(1, i+1) for i,a in enumerate(conv(v,c))]) == c
    x = Q(25,34)
    assert Q(1,2)+2*x-max(Q(5,2),Q(17,5)*x) == -Q(9,17)


if __name__ == "__main__":
    exposed()
    masks()
    print(geometry(), "centered paths, shared Haar products, incidence and site powers passed")
