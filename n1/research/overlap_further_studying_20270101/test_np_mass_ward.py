"""Exact geometry, polarization, sign, and rank checks for mass Ward recovery."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_bounded_probes import rank, sign, square


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def tensor(a, b):
    return tuple(x*y for x in a for y in b)


def check_path(D, edges):
    assert tuple(map(sum, zip(*edges))) == D
    for i in range(len(edges)):
        for j in range(i+1, len(edges)+1):
            assert (square(tuple(map(sum, zip(*edges[i:j])))) == 0) == (j == i+1)


def paths():
    D = (3, 1, 2, 4)
    basis = [(1, t) for t in range(6)]
    same, mixed = [], []
    for a, b in permutations(basis, 2):
        t, w = a[1], b[1]
        r = tuple(Q(w*x-y, w-t) for x, y in zip(D[:2], D[2:]))
        s = tuple(Q(y-t*x, w-t) for x, y in zip(D[:2], D[2:]))
        assert det(r, s)
        check_path(D, (tensor(a, r), tensor(b, s)))
        same.append(tensor(a, b))
    for a, b in product(basis, repeat=2):
        # Bring both endpoint spinors to e_1. Factor back in original bases.
        z = D[3]-a[1]*D[1]-b[1]*D[2]+a[1]*b[1]*D[0]
        if not z:
            continue
        for c in range(6):
            u = (1, a[1]+1)
            v = (1, b[1]+z)
            r = (c, D[1]-v[1]-(D[0]-1-c)*b[1])
            s = (D[0]-1-c, D[2]-u[1]-a[1]*c)
            if det(r, v) and det(u, s):
                check_path(D, (tensor(a, r), tensor(u, v), tensor(s, b)))
                mixed.append(tensor(a, b))
                break
    assert rank(same) == rank(mixed) == 4


def epsilon(a):
    return sign(a) if len(set(a)) == 3 else 0


def sign_test():
    # The two X's at x, three X's at y. External colors pair in order.
    total = 0
    for colors in product(range(3), repeat=3):
        for u in permutations(range(2)):
            p = (colors[0], colors[u[0]+1], colors[u[1]+1])
            for v in permutations(range(3)):
                q = tuple(colors[j] for j in v)
                total += sign(u)*sign(v)*epsilon(p)*epsilon(q)
    assert total == 72


def symmetric_pairs(n):
    return [(i, j) for i in range(n) for j in range(i, n)]


def symmetric(a, b, i, j):
    return a[i]*b[j] + a[j]*b[i]


def vandermonde(n):
    return [[(j+1)**i for i in range(n)] for j in range(n)]


def polarization():
    f, s = vandermonde(6), vandermonde(4)
    assert rank([[symmetric(f[a], f[b], i, j) for i, j in symmetric_pairs(6)]
                 for a, b in symmetric_pairs(6)]) == 21
    assert rank([[f[c][p]*symmetric(s[a], s[b], i, j)
                  for p in range(6) for i, j in symmetric_pairs(4)]
                 for c in range(6) for a, b in symmetric_pairs(4)]) == 60


def endpoints():
    # All pairing choices on K(x), T(y) and the 6 external endpoints,
    # with the exterior Wick ordered. Count the leading assignments.
    # F, X, X, X, X, X on exterior legs, blocking x,x,x,y,y,y.
    sites = (0, 0, 0, 1, 1, 1)
    kinds = (4, 3, 3, 3, 3, 3)
    for k_site, expected in [(0, 12), (1, 0)]:
        powers = []
        for p in permutations(range(6)):
            if p[0] != 0:
                continue
            powers.append(sum(kinds[j] for j in range(6)
                              if k_site ^ sites[p[j]] == sites[j]))
        assert powers.count(19) == expected
        assert all(n <= 19 for n in powers)
    # All double/single choices in each mass path. Interior capacity
    # forces the all-single pattern at a simultaneous nonzero pole.
    for n in (2, 3):
        assert [m for m in product((1, 2), repeat=n)
                if all(x+y <= 2 for x, y in zip(m, m[1:]))] == [(1,)*n]


if __name__ == "__main__":
    paths()
    sign_test()
    polarization()
    endpoints()
    print("Both endpoint ranks 4, FF rank 21, FXX rank 60, sign 72, TT powers passed")
