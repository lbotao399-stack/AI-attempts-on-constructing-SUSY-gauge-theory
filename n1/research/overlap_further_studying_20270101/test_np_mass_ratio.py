"""Rational checks for mass-ratio.md and the slot gain in terminal-four.md."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import eye, matrix, product, solve


def scale(b, a):
    return [[b*x for x in row] for row in a]


def schedule(a, ratios, h, stages):
    assert len(ratios) == len(stages)
    a0 = a*prod(ratios)
    c, g = eye(2), eye(2)
    z = a0**3 / h**2
    for ratio, (x, y) in zip(ratios, stages):
        # m=(1,1) is a right eigenvector, even for nonsymmetric factors.
        lam = Q(1)+Q(x, 35)
        m = scale(lam/ratio**3, matrix([[1-x, x], [y, 1-y]]))
        c = solve(m, c)
        g = product(g, scale(ratio**3/lam, m))
        z /= lam
    c = scale(1/h**2, c)
    assert scale(a**3, product(c, g)) == scale(z, eye(2))
    assert product(g, [[1], [1]]) == [[1], [1]]
    return c, g, z


def gram(c, a):
    m = scale(a**4, product(c, [[1], [1]]))
    return product(matrix(zip(*m)), product([[7, 1], [1, 3]], m))[0][0]


def compare():
    for j in range(1, 21):
        a = Q(1, 3**(5+j))
        c, g, z = schedule(a, [3]*5, Q(5),
                           [(Q(k, j+31), Q(k+1, j+31)) for k in range(5)])
        d, f, w = schedule(a, [9, 27, 3], Q(23),
                           [(Q(2, j+9), Q(1, j+9)), (Q(1, 5), Q(1, 7)),
                            (Q(3, 17), Q(1, 9))])
        u = solve(d, c)
        assert product(u, [[1], [1]]) == [[z/w], [z/w]]
        assert scale(w/z, product(u, g)) == f
        assert gram(d, a)/gram(c, a) == (w/z)**2
        # Dropping G generally introduces the wrong microscopic charge.
        assert d[1][0] != 0 and product(d, f)[1][0] == 0
        assert scale(a**4, product(d, f)) == scale(a*w, eye(2))


def act(word, occupied):
    # Ordered CAR word applied to a ket, with positive labels for creations.
    coefficient = 1
    for letter in reversed(word):
        bit = 1 << (abs(letter)-1)
        if bool(occupied & bit) == (letter > 0):
            return 0, 0
        coefficient *= (-1)**((occupied & (bit-1)).bit_count())
        occupied ^= bit
    return occupied, coefficient


def terminal():
    # Four holes in the bra must be filled. The extra pairs give nonzero
    # contractions. Their weighted norm stays one at all slot weights.
    for pairs in range(8):
        word = [1, 2, 3, 4] + [a for x in range(5, 5+pairs) for a in (-x, x)]
        assert act(word, 0) == (15, 1)
        for h in (3, 11, 31, 197):
            relative = Q(h**4, h**len(word))
            assert relative == Q(1, h**(2*pairs))
            if pairs:
                assert relative <= Q(1, h*h)
    assert act([1, 2, 3, 5], 0)[0] != 15


if __name__ == "__main__":
    compare()
    terminal()
    print("20 schedule ratios and 32 missing-slot contractions passed")
