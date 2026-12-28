"""Exact finite algebra tests of centered_bv.md.

Work after eta=iY, chi=iZ and alpha=i ell so every coefficient is rational.
The even frame is a Heisenberg frame of zero divergence. The kinetic skew
matrix varies in rank and need not be inverted. The independent expansions
compare equations (3)-(12), including insertion of a chi antifield.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
import unittest

alg = run_path(str(Path(__file__).with_name("graded.py")))
Poly = alg["Poly"]
n = 12
one = alg["unit"](n)
zero = Poly()
odd, even = alg["variables"](13, n)
X, Z, xi = odd[:4], odd[4:8], odd[8:11]
p, pp = even[:4], even[4:8]
u, v, w, z = even[8:]
pairs = range(4)
dirs = range(3)
C = [[(-1)**i if j == i ^ 1 else 0 for j in pairs] for i in pairs]
B = [[-c for c in row] for row in C]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), zero)


def matvec(A, x):
    return [dot(row, x) for row in A]


def bilinear(x, A, y):
    return dot(x, matvec(A, y))


def deriv(a, F):
    out = F.even(8+a)
    return out+u*F.even(10) if a == 1 else out


def matmul(left, right):
    return [[dot(row, col) for col in zip(*right, strict=True)] for row in left]


def frame(F):
    return sum((deriv(a, F.odd(8+a)) for a in dirs), zero) - xi[2]*F.odd(9).odd(8)


def lap(F, full=False):
    return frame(F)-sum((F.even(i).odd(i) for i in range(8 if full else 4)), zero)


def skew(entries):
    return [[entries.get((i, j), zero)-entries.get((j, i), zero)
             for j in pairs] for i in pairs]


# A=CD. At u=v=w=0 the kinetic matrix is zero.
A = skew({(0, 1): u, (0, 2): v, (0, 3): u*v, (1, 2): w, (2, 3): 2*u})
D = matmul(B, A)
K = matmul([[(i == j)*one-D[i][j] for j in pairs] for i in pairs], B)
dD = [[[deriv(a, d) for d in row] for row in D] for a in dirs]
dA = [matmul(C, d) for d in dD]
dB = [matmul(d, B) for d in dD]
g = v*u+w


def weighted_lap(F, full=False):
    # W0=e^g may be kept as a formal integrating factor.
    return lap(F, full)+sum((deriv(a, g)*F.odd(8+a) for a in dirs), zero)


def kinetic(x, a):
    return -Q(1, 2)*bilinear(x, a, x)


free = kinetic(X, A)
aux = -kinetic(Z, C)
efree, ifree = free.exp(n, 2), (-free).exp(n, 2)
eaux, iaux = aux.exp(n, 2), (-aux).exp(n, 2)


def project(F):
    F = eaux*F
    # Setting pp=0 does not discard terms until after differentiating.
    F = Poly((key, c) for key, c in F.items() if not any(key[1][4:8]))
    for i in range(4, 8):
        F = F.odd(i)
    return heat(F)


def heat(F, sign=1):
    # The two pair derivatives commute and square to zero separately.
    for i in (0, 2):
        F = F+sign*F.odd(i+1).odd(i)
    return F


def conjugated(F):
    return heat(ifree*weighted_lap(efree*heat(F, -1)))


def explicit(F):
    out = frame(F)
    G = [F.even(i) for i in pairs]
    for i in pairs:
        Y = (-1)**(i ^ 1)*G[i ^ 1]  # sum_j C_{ji} partial_{p_j}F
        out += dot(D[i], X)*Y-dot(K[i], [Y.odd(j) for j in pairs])
    for a in dirs:
        Y = F.odd(8+a)
        tr = sum((dD[a][j][j] for j in pairs), zero)
        out += (deriv(a, g)+kinetic(X, dA[a])+Q(1, 2)*tr)*Y
        for j in pairs:
            out -= dot(dD[a][j], X)*Y.odd(j)
            for k in pairs:
                out += Q(1, 2)*dB[a][j][k]*Y.odd(k).odd(j)
    return out


def interaction(x):
    return x[0]*x[1]+v*x[2]*x[3]+u*x[0]*x[2]


Yc = interaction(X)
Y = interaction([x+y for x, y in zip(X, Z, strict=True)])
eY, eYc, iYc = Y.exp(n, 4), Yc.exp(n, 2), (-Yc).exp(n, 2)


def delta(F):
    return iYc*explicit(eYc*F)


def parity(F):
    orders = {m.bit_count() % 2 for (m, _), c in F.items() if c}
    assert len(orders) <= 1
    return next(iter(orders), 0)


def bracket(fn, val, deg):
    s = (-1)**(deg*parity(val))
    return lambda arg: fn(val*arg)-s*val*fn(arg)


def derived(fn, *args):
    deg = 1
    for arg in args:
        fn = bracket(fn, arg, deg)
        deg += parity(arg)
    return fn(one)


class Checks(unittest.TestCase):
    def test_frame(self):
        self.assertEqual(deriv(0, deriv(1, g))-deriv(1, deriv(0, g)), deriv(2, g))
        self.assertTrue(deriv(2, g))
        terms = [one, u*w*xi[0]*xi[1], v*w*xi[0]*xi[1]*xi[2]]
        for i in pairs:
            for j in pairs:
                terms.append((p[i]+w*p[(i+1) % 4])*X[j]*xi[1]*xi[2])
        for i, j, k in product(dirs, pairs, pairs):
            terms.append(xi[i]*X[j]*X[k]*(one+u*v*w))
        for F in terms:
            self.assertEqual(conjugated(F), explicit(F))
            self.assertFalse(explicit(explicit(F)))
            self.assertFalse(delta(delta(F)))

    def test_projection(self):
        L = [x+y for x, y in zip(X, Z, strict=True)]
        self.assertEqual(project(one), one)
        self.assertEqual(project(eY), eYc)
        for degree in range(1, 5):
            a = b = one
            for j in range(degree):
                a *= L[j]
                b *= X[j]
            self.assertEqual(project(a), b)
            for i in pairs:
                self.assertEqual(project(X[i]*a), X[i]*b+(-1)**(i+1)*b.odd(i ^ 1))
        for i in pairs:
            for j in pairs:
                f = (pp[i]*Z[j]+p[i]*X[j])*xi[0]*xi[1]*(one+w)*L[(i+1) % 4]
                glob = ifree*iaux*weighted_lap(efree*eaux*f, full=True)
                self.assertEqual(project(glob), explicit(project(f)))

    def test_shift_and_master(self):
        # Nilpotent odd coefficients include a commuting external spinor z.
        # All exponentials below terminate by exterior degree, with no
        # truncation in z, p or the link coordinates.
        alpha = [z*xi[0], z*xi[1], z*xi[2], p[3]*odd[11]]
        H0 = xi[0]*xi[2]*v
        H = H0+dot(alpha, X)+pp[0]*odd[12]*Z[2]
        shift = matvec(B, alpha)
        Hc = (H0+dot(alpha, X)-Q(1, 2)*dot(alpha, shift)
              +interaction([x-y for x, y in zip(X, shift, strict=True)])-Yc)
        eH, eHc, iHc = H.exp(n, 7), Hc.exp(n, 7), (-Hc).exp(n, 7)
        self.assertEqual(eHc*iHc, one)
        self.assertEqual(project(eY*eH), eYc*eHc)
        for j in pairs:
            self.assertEqual(project((X[j]+Z[j])*eY*eH), (X[j]-shift[j])*eYc*eHc)
        unprojected = ifree*iaux*weighted_lap(efree*eaux*eY*eH, full=True)
        m = iHc*delta(eHc)
        self.assertTrue(m)
        self.assertEqual(project(unprojected), eYc*eHc*m)
        self.assertFalse(delta(eHc*m))
        l1 = derived(delta, Hc)
        l2 = derived(delta, Hc, Hc)
        l3 = derived(delta, Hc, Hc, Hc)
        self.assertTrue(l3)
        self.assertEqual(m, l1+Q(1, 2)*l2+Q(1, 6)*l3)
        self.assertFalse(derived(delta, Hc, Hc, Hc, Hc))

    def test_ternary(self):
        seen = 0
        for a, i, j in product(dirs, pairs, pairs):
            h = derived(delta, xi[a], X[i], X[j])
            self.assertEqual(h, -dB[a][i][j])
            seen += bool(h)
            self.assertFalse(derived(delta, xi[a], X[i], X[j], u*p[1]))
        self.assertGreater(seen, 0)


if __name__ == "__main__":
    unittest.main()
