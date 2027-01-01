"""Synthetic charge, graph and filtration tests. No lattice values."""
from fractions import Fraction as Q
from itertools import product as tuples
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, matrix, product, solve, eye
from lift_ranks import positive, interval, multiplicity, charge, doubled


def shear(n, salt):
    return matrix([[0 if i > j else 1 if i == j else
                    Q((salt+i+3*j) % 5-2, 3) for j in range(n)]
                   for i in range(n)])


def columns(k, m):
    # At a fixed cut lower-dimensional terms can be huge after scaling.
    if not k:
        return [[] for _ in range(3)]
    a = product(shear(k, 0), matrix([
        [m**(6*(k-1-i))*(i == j) for j in range(k)] for i in range(k)]))
    return [r + [sum(r)] for r in a]+[[Q(0)]*(k+1) for _ in range(3-k)]


def experiment(nonzero, m):
    # Grades separated by six. The image at the lowest target from the
    # highest source can be cancelled by the middle grade.
    q = matrix([[int(nonzero[0]), 2, 6+int(nonzero[2])],
                [0, 1, 3], [0, 0, int(nonzero[1])]])
    expected = {(1, 1): nonzero[0], (2, 2): 1, (3, 3): nonzero[1],
                (3, 1): nonzero[2] and not (nonzero[0] or nonzero[1])}
    b, b1 = shear(3, 2), shear(3, 1)
    s = columns(3, m)
    j = product(b, product(q, s))
    c = product(b1, s)
    true = product(product(b, q), solve(b1, eye(3)))
    assert charge(c, j) == true
    # Model a small error on one redundant column.
    j[2][-1] += Q(1, m)
    approx = charge(c, j)
    assert max(abs(z) for r in add(true, approx, -1) for z in r) <= Q(5, m)
    ranks = {}
    for a, u in tuples(range(4), repeat=2):
        if a == u == 0:
            ranks[a, u] = (0, 0)
            continue
        block = columns(u, m)
        jq = product(q, columns(a, m)) if a else [[] for _ in range(3)]
        h = product(b, [x+y for x, y in zip(jq, block)])
        h[-1][0] += Q(1, m)
        ranks[a, u] = interval(h, Q(1, 128), Q(1, m))
    for a, u in tuples(range(1, 4), repeat=2):
        n = int(expected.get((a, u), 0))
        assert multiplicity(ranks[a, u-1], ranks[a, u], ranks[a-1, u-1],
                            ranks[a-1, u]) == (n, n)


def check():
    assert positive([[0, -2, 0], [-2, 0, 0], [0, 0, 0]]) == 1
    for mask in tuples([0, 1], repeat=3):
        experiment(mask, 128**2)
    for a, b in tuples(range(-3, 4), repeat=2):
        x = [[a, b], [-b, a]]
        y = [[b, a], [-a, b]]
        # Rows have equal squared length, Hermitian inner product 2i(a²-b²).
        for t in [Q(1, 2), Q(2), Q(3), Q(6)]:
            n = int(2*abs(a) > t)+int(2*abs(b) > t)
            assert interval(x, t, imag=y) == (n, n)
            assert interval(doubled(x, y), t) == (2*n, 2*n)
    assert interval([[2, 0], [0, 3]], 2, Q(1, 4)) == (1, 2)
    assert interval([[0]], 2, 2) == (0, 0)
    assert interval([[0]], 2, 3) == (0, 1)
    print("72 filtered counts, 8 charge matrices and 196 complex thresholds passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
