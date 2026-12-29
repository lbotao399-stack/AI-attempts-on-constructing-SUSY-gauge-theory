"""Finite checks for sqcd_window.md and sqcd_site.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import exp, factorial, gamma, prod
from unittest import TestCase, main

import numpy as np
from scipy.integrate import quad


def singular(Z):
    return np.linalg.svd(Z, compute_uv=False)


def tail(Z, r):
    return sum(singular(Z)[r:]**2)


def symmetric(x, j):
    return sum(prod(t) for t in combinations(x, j))


def theta(Z, r):
    x = singular(Z)**2
    return symmetric(x, r+1)/(1+symmetric(x, r)) if r else sum(x)


def parity(p):
    return (-1)**sum(x > y for x, y in combinations(p, 2))


def polarized(d, b, j):
    # det(Y^T X)^j with independent complex arrays X and Y of shape d by b.
    determinant = Counter()
    for rows in combinations(range(d), b):
        for p in permutations(range(b)):
            for q in permutations(range(b)):
                word = [i*b+s for i, s in zip(rows, p, strict=True)]
                word += [(d+i)*b+s for i, s in zip(rows, q, strict=True)]
                determinant[tuple(sorted(word))] += parity(p)*parity(q)
    poly = Counter({(): 1})
    for k in range(j):
        result = Counter()
        for x, u in poly.items():
            for y, v in determinant.items():
                result[tuple(sorted(x+y))] += u*v
        poly = result
    return poly


def normal(rng, shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)


class Window(TestCase):
    def test_angular_constants(self):
        # Choose P=det(Y^T X)^j. It is nonnegative on Y=conj(X). Compare the
        # complex spherical average with the real Gaussian on that real slice.
        for d, b, j in [(2, 1, 3), (2, 2, 2), (4, 1, 2), (4, 2, 2),
                        (4, 3, 1), (4, 4, 1), (2, 3, 1)]:
            poly = polarized(d, b, j)
            if d < b:
                self.assertFalse(poly)
                continue
            deg = b*j
            dim = 2*d*b
            p = dim+2*deg
            angular = sum(Q(c*c*factorial(dim-1), factorial(p-1))
                          *prod(factorial(k) for k in Counter(word).values())
                          for word, c in poly.items())
            # Real Gaussian: X complex standard and Y=conj(X), so det(X*X)
            # factors into the squared lengths of orthogonalized columns.
            real = prod(prod(range(d-i, d-i+j)) for i in range(b))
            factor = factorial(deg)*prod(Q(factorial(i), factorial(i+j)) for i in range(b))
            self.assertEqual(angular*factorial(p-1)/factorial(dim-1),
                             factorial(deg)*real/factor)

    def test_bottom_blocks(self):
        rng = np.random.default_rng(20111)
        for N in range(2, 7):
            r = N-2
            for f in (N-1, N, N+2):
                b = f-r
                X = normal(rng, (N, f))
                W = X[r:, r:]
                for s in (100., 1000., 10000.):
                    Y = X.copy()
                    Y[:r, :r] += s*np.diag(np.arange(1, r+1))
                    A, B = Y[:r, :r], Y[:r, r:]
                    K = np.linalg.solve(A, B)
                    H = np.block([[np.eye(r), -K], [np.zeros((b, r)), np.eye(b)]])
                    M = Y[r:, :r]@np.linalg.inv(A)
                    G = np.block([[np.eye(r), np.zeros((r, 2))], [-M, np.eye(2)]])
                    small = W-Y[r:, :r]@K
                    direct = G@Y@H
                    np.testing.assert_allclose(direct[r:, r:], small, atol=2.e-14)
                    np.testing.assert_allclose(direct[:r, r:], 0, atol=2.e-14)
                    np.testing.assert_allclose(direct[r:, :r], 0, atol=2.e-14)
                    estimate = (1+np.linalg.norm(K))*(1+np.linalg.norm(M))
                    ratio = singular(Y)[r:]/singular(small)
                    self.assertTrue(np.all((ratio <= estimate+1.e-12)
                                           & (ratio >= 1/estimate-1.e-12)))
                    distance = abs(tail(Y, r)-np.linalg.norm(W)**2)
                    error = abs(theta(Y, r)-tail(Y, r))
                    diff = np.linalg.norm(Y[r:, :r]@K)
                    delta = (estimate-1)*np.linalg.norm(small)+diff
                    self.assertLessEqual(distance, delta*(2*np.linalg.norm(W)+delta)+1.e-12)
                    # e_{r+1} >= product(large) times tail and <= e_r times
                    # tail. Bound the mixed terms by a product of binomials.
                    if r:
                        lower = (s-np.linalg.norm(X))**2
                        tail_val = tail(Y, r)
                        upper = tail_val*(lower**(-r)+np.expm1(r*np.log1p(tail_val/lower)))
                        self.assertLessEqual(theta(Y, r), tail_val+1.e-13)
                        self.assertLessEqual(error, upper+1.e-12)
                    else:
                        self.assertLessEqual(error, 1.e-13)
                # Vacuum with r+1 or more independent directions.
                self.assertGreater(theta(100*X, r), 1000*theta(X, r))

    def test_large_strength(self):
        # Residual Gaussian examples. Site radial moments factorize after
        # expansion into monomials, including the smooth r=0 gate in (2).
        for p in (4, 7, 15):
            for strength in (2., 10., 70., 400.):
                def moment(v):
                    return exp(-v-v/strength-1/(v*strength))*v**(p-1)
                val = quad(moment, 0., np.inf, epsabs=1.e-11)[0]/gamma(p)
                self.assertLess(val, 1.)
                self.assertGreater(val, 1.-(p+1/(p-1))/strength)
                self.assertLess(val, (strength/(1+strength))**p)

    def test_deformation(self):
        rng = np.random.default_rng(305)
        # Check polynomial derivative of the ratio via squared minors.
        Z = normal(rng, (4, 3))
        shift = normal(rng, Z.shape)

        def minor(j):
            value, deriv = 0., 0.
            for row in combinations(range(4), j):
                for col in combinations(range(3), j):
                    X = Z[np.ix_(row, col)]
                    D = shift[np.ix_(row, col)]
                    a = np.linalg.det(X)
                    value += abs(a)**2
                    for k in range(j):
                        B = X.copy()
                        B[:, k] = D[:, k]
                        deriv += 2*(np.conjugate(a)*np.linalg.det(B)).real
            return value, deriv
        a, da = minor(3)
        b, db = minor(2)
        q, dq = a/(1+b), (da*(1+b)-a*db)/(1+b)**2
        alpha, delta = .25, .02
        u = np.linalg.norm(Z)**2
        du = 2*np.vdot(Z, shift).real
        w = exp(-alpha*q-1/(alpha**2*u))
        expected = delta*w*(-alpha*dq+du/(alpha**2*u**2))/(1+delta*w)

        def term(x):
            return np.log1p(delta*exp(-alpha*theta(x, 2)-1/(alpha**2*np.linalg.norm(x)**2)))

        h = 1.e-5
        self.assertAlmostEqual(expected, (term(Z+h*shift)-term(Z-h*shift))/(2*h), places=9)


if __name__ == "__main__":
    main()
