"""Finite identities and failure controls. All readings here are synthetic."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import (Q, add, compress, eye, lowering_system, matrix,
                             pair_maps, product, recover, ward, zero)


def expect_error(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("did not reject inconsistent data")


def run():
    grades = [(16, 7), (20, 11), (12, 4), (16, 8)]
    t0 = zero(4, 4)
    t0[3][0] = Q(-5, 8)
    t = matrix(t0)
    t[2][0], t[2][1], t[3][1] = Q(-3, 11), Q(8, 37), Q(4, 13)
    assert product(t, t) == zero(4, 4)
    total = 0
    for h in (2, 5, 17, 103, 1009):
        c = [[Q(3)]]
        ay = matrix([[0], [0], [Q(2, h)], [Q(-1, h)]])
        za = matrix([[Q(3, h), Q(-2, h), 0, 0]])
        i, pi = pair_maps(c, ay, za)
        # d in the ambient space, including the direction invisible to P.
        aa = add(t, product(ay, [[x/3 for x in za[0]]]))
        d = zero(7, 7)
        d[1] = [c[0][0], 0] + za[0] + [0]
        for k in range(4):
            d[2+k] = [ay[k][0], 0] + aa[k] + [0]
        d[4][6] = Q(5, 3)
        assert product(d, d) == zero(7, 7)
        j = eye(6) + zero(1, 6)
        p = eye(7)[:6]
        cut = compress(p, d, j)
        assert product(d, j) == product(j, cut)
        assert product(pi, i) == eye(4)
        assert product(cut, i) == product(i, t)
        assert product(pi, cut) == product(t, pi)
        assert aa != t
        axial = zero(7, 7)
        for k, charge in enumerate([7, 8, 7, 11, 4, 8, 7]):
            axial[k][k] = Q(charge)
        axial[5][4], axial[4][5] = Q(-1, 2*h), Q(1, 3*h)
        axial[2][3], axial[3][2] = Q(1, 4*h), Q(1, 5*h)
        axial[1][4], axial[2][0] = Q(1, 7*h), Q(1, 8*h)
        axial[6][2] = Q(-1, h)
        f = compress(p, axial, j)
        b = add(product(axial, j), product(j, f), -1)
        assert product(p, b) == zero(6, 6)
        e = compress(p, d, b)
        k = compress(p, ward(d, axial), j)
        assert ward(cut, f) == add(k, e, -1) != k
        fa, ga = (compress(pi, a, i) for a in (f, add(k, e, -1)))
        assert recover(grades, fa, ga, t0) == t
        assert recover(grades, fa, compress(pi, k, i), t0,
                       check_full=False) != t
        slots, a, rhs = lowering_system(grades, fa, ga, t0)
        assert slots == [(2, 0), (2, 1), (3, 1)]
        assert all(row[0]/a[z][z] != t[u][v]
                   for z, ((u, v), row) in enumerate(zip(slots, rhs)))
        assert all(abs(a[z][z]-m) < Q(1, h*h) for z, m in enumerate([4, 8, 4]))
        wrong = matrix(ga)
        wrong[0][0] += 1
        expect_error(lambda: recover(grades, fa, wrong, t0))
        total += 1
    # At eta=2 the estimate cannot guarantee invertibility.
    expect_error(lambda: recover([(10, 5), (6, 2)], [[3, 0], [0, 4]],
                                 zero(2, 2), zero(2, 2)))
    for src, tgt in [((10, 5), (6, 2)), ((14, 5), (10, 2)),
                     ((16, 7), (12, 4))]:
        f = [[src[1], 0], [0, tgt[1]]]
        assert lowering_system([src, tgt], f, zero(2, 2), zero(2, 2))[1] == [[4]]
    assert recover([(2, 2)], [[2]], [[0]], [[0]]) == [[0]]
    print("Axial Ward inversion:", total, "mixed rational examples, controls passed")


if __name__ == "__main__":
    run()
