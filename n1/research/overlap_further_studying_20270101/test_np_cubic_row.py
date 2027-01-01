"""Rational rank-one tests for cubic-row.md."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import matrix, product, add, zero, eye, solve


def transpose(a):
    return matrix(zip(*a))


def dot(a, b):
    return product(transpose(a), b)[0][0]


def square(a):
    return sum(x*x for row in a for x in row)


def scale(s, a):
    return [[s*x for x in row] for row in a]


def test(k):
    t = Q(k % 11, k+7)
    u, w = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    v = matrix([[0], [u], [w], [0]])
    assert dot(v, v) == 1
    gain = Q(3**(3*k), (k+1)**3)
    top = matrix([[u, w, 0], [-w, u, 0], [0, 0, 1]])
    assert product(top, transpose(top)) == eye(3)
    lifted = [[Q(1), Q(k), Q(1), Q(2)]]
    lifted += [[Q(0)]+row for row in scale(gain, top)]
    c = product(matrix([[0, 1, 0, 0]]), lifted)
    assert c == scale(gain, transpose(v))
    assert square(c) == gain**2 and c[0][-1] == 0
    assert product(c, solve(lifted, eye(4))) == matrix([[0, 1, 0, 0]])

    l = matrix([[k], [Q(3, k+1)], [-2]])
    full = matrix([[0, 0, 0, 0], [1, -2, 7, k], [k, 0, k+1, 1]])
    b = add(full, product(l, c), -1)
    perp = add(eye(4), product(v, transpose(v)), -1)
    assert product(full, perp) == product(b, perp)
    for r in (eye(3), matrix([[0, 1, 0], [k, 2, -3]])):
        assert product(r, add(full, b, -1)) == product(product(r, l), c)
    diff = matrix([[Q((i+j*k) % 7-3, 7*k+1) for i in range(4)] for j in range(3)])
    approx = scale(1/gain, product(add(add(full, diff), b, -1), v))
    assert square(add(approx, l, -1))*gain**2 <= square(diff)
    assert square(product(add(approx, l, -1), c)) <= square(diff)
    assert -product([b[0]], v)[0][0]/gain == l[0][0]

    # Equation space spanned by e_2 and e_3, with a tiny or zero pairing.
    proj = matrix([[int(i == j and i > 1) for j in range(4)] for i in range(4)])
    g = product(proj, v)
    rho2 = square(g)
    src = matrix([[3], [1], [0], [k]])
    if rho2:
        d = scale(-dot(v, src)/rho2, g)
        assert product(proj, d) == d
        assert product(c, add(src, d)) == zero(1, 1)
        assert square(d) == dot(v, src)**2/rho2
        alt = add(d, matrix([[0], [0], [0], [k]]))
        assert product(c, add(src, alt)) == zero(1, 1)
        assert square(alt) > square(d)
    else:
        assert product(c, proj) == zero(1, 4) and dot(v, src) != 0
    return bool(rho2)


if __name__ == "__main__":
    seen = [test(k) for k in range(1, 122)]
    assert sum(seen) == 110
    print("121 signed rows, 242 changes of detector, 110 null corrections and 11 obstructions passed")
