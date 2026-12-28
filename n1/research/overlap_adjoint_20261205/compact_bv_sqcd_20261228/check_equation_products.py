"""Exact evaluation of colliding rows in one variable mixed spin block.

q(u)^12 on [-1,1] is zero at both ends.  The half-overlap has four
zero modes at u=0.  All polynomials and integrals are rational.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from pathlib import Path
from runpy import run_path
import unittest

alg = run_path(str(Path(__file__).with_name("graded.py")))
zero = alg["Poly"]()
one = alg["unit"](1)
x, (u,) = alg["variables"](4, 1)
ran = range(4)
r = 12
t, d = one-u*u, one+u*u
q = t*d
powers = [one]
for j in range(r):
    powers.append(powers[-1]*q)
dq = q.even(0)
h = [[u*u, zero, u, zero], [zero, u*u, zero, u],
     [-u, zero, u*u, zero], [zero, -u, zero, u*u]]
# H=qD, R=q^2 D'. Use C=diag(-J,J).
H = [[f*t for f in row] for row in h]
R = [[f.even(0)*q-f*dq for f in row] for row in H]
C = [(-1)**(i+1) if i < 2 else (-1)**i for i in ran]
B = [[row[j ^ 1]*C[j] for j in ran] for row in R]  # q^2 D' C^{-1}


def dot(row, vec):
    return sum((a*b for a, b in zip(row, vec, strict=True)), zero)


def skew_term(y):
    return Q(1, 2)*sum((B[i][j]*y.odd(j).odd(i) for i, j in product(ran, repeat=2)), zero)


def derivative(y):
    return y[0].even(0)*q-y[1]*dq*y[0], y[1]+1


@cache
def moment(m, mask, j):
    # From the occupied wedge (u1,1)^T/sqrt(1+u^2), with paired columns.
    numerators = {0: u*u, 9: u, 6: -u, 15: -one}
    if mask not in numerators:
        return Q(0)
    return sum((l*Q(2, 1+j+k)
                for (_, (k,)), l in (powers[r-1-m]*t*numerators[mask]).items()
                if (j+k) % 2 == 0), Q(0))


def value(y):
    """Unnormalized integral of a centered polynomial represented as A/q^m."""
    a, m = y
    assert 0 <= m < r
    return sum((z*moment(m, mask, j) for (mask, (j,)), z in a.items()), Q(0))


def row(P):
    """Gauge equation on a polynomial, including internal contractions."""
    tr = Q(1, 2)*sum((R[i][i] for i in ran), zero)
    quadratic = -Q(1, 2)*sum((C[i]*x[i]*dot(R[i ^ 1], x) for i in ran), zero)
    a = (r*dq*q+tr+quadratic)*P+powers[2]*P.even(0)
    return a-sum((dot(R[i], x)*P.odd(i) for i in ran), zero)+skew_term(P), 2


def fermion(i, P):
    k = C[i]*(q*P.odd(i ^ 1))
    # K=(1-D) C^{-1}
    k = -k+sum((H[i][j]*C[j]*P.odd(j ^ 1) for j in ran), zero)
    return dot(H[i], x)*P-k, 1


def mul(*items):
    a, m = one, 0
    for p, k in items:
        a, m = a*p, k+m
    return a, m


def odd_sign(P):
    degrees = {(-1)**mask.bit_count() for mask, _ in P}
    assert len(degrees) == 1
    return next(iter(degrees))


def spectator(P, Y):
    """All four terms on the second right hand side of Equations (3)."""
    y, m = Y
    dy, _ = derivative(Y)
    return (-P*dy*q, P*sum((dot(R[i], x)*y.odd(i) for i in ran), zero),
            -odd_sign(P)*sum((B[i][j]*P.odd(i)*y.odd(j)
                              for i, j in product(ran, repeat=2)), zero),
            -P*skew_term(y))


def data():
    a, b, c, e = x
    return (one, u, a*b+u*b*e, a+u*c, (one+u)*b, u*b+c, a*c+u*a*e,
            a*b*c, a*b*c*e+u*one, d*a*e+b*c)


class Checks(unittest.TestCase):
    def test_singular(self):
        self.assertGreater(value((one, 0)), 0)
        for i, j in product(ran, repeat=2):
            self.assertEqual(B[i][j], -B[j][i])
            self.assertEqual(H[i][j].get((0, (0,)), 0), 0)
            h2 = sum((h[i][k]*h[j][k] for k in ran), zero)
            self.assertEqual(2*h2, d*(h[i][j]+h[j][i]))
        self.assertNotEqual(value((x[0]*x[1]*x[2]*x[3], 0)), 0)
        for p in data():
            self.assertEqual(value(row(p)), 0)
            for j in ran:
                self.assertEqual(value(fermion(j, p)), 0)

    def test_collisions(self):
        witnessed = [False]*4
        cross = False
        for i, j, k in permutations(range(7), 3):
            P, U, V = (data()[a] for a in (i, j, k))
            y, w = row(U), row(V)
            if i % 2:
                w = fermion(k % 4, V)
            Y = mul(y, w)
            expected = value(mul(row(P), Y))
            numbers = [value((a, Y[1]+2)) for a in spectator(P, Y)]
            self.assertEqual(sum(numbers), expected)
            for idx, z in enumerate(numbers):
                witnessed[idx] |= bool(z)
            # Independent product-rule expansion of the last deletion.
            a, b = y[0], w[0]
            joint = odd_sign(a)*sum((B[l][m]*a.odd(l)*b.odd(m)
                                     for l, m in product(ran, repeat=2)), zero)
            self.assertEqual(skew_term(a*b), skew_term(a)*b+a*skew_term(b)+joint)
            cross |= bool(value((P*joint, Y[1]+2)))
            # A fourth independently inserted equation in the spectator.
            Y4 = mul(Y, row(one))
            self.assertEqual(value(mul(row(P), Y4)),
                             value((sum(spectator(P, Y4), zero), Y4[1]+2)))
        self.assertTrue(all(witnessed))
        self.assertTrue(cross)


if __name__ == "__main__":
    unittest.main()
