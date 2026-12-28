"""Gauge-frame signs for SO(5)/SO(4) and the projected velocity on a bond."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

gr = run_path(str(Path(__file__).with_name("graded.py")))
Poly = gr["Poly"]


def basis(n, i, j):
    T = np.zeros((n, n))
    T[i, j], T[j, i] = 1, -1
    return T


def add(*args):
    return [[sum((m[i][j] for m in args), Poly()) for j in range(5)] for i in range(5)]


def neg(A):
    return [[-x for x in row] for row in A]


def mul(A, B):
    return [[sum((A[i][k]*B[k][j] for k in range(5)), Poly())
             for j in range(5)] for i in range(5)]


def skew(coords, pairs):
    X = [[Poly() for _ in range(5)] for _ in range(5)]
    for (i, j), x in zip(pairs, coords, strict=True):
        X[i][j], X[j][i] = x, -x
    return X


def proj(A):
    return [row[:4] for row in A[:4]]


def tangent(x):
    return sum(x[j]*basis(5, j, 4) for j in range(4))


def frame(v):
    """Horizontal section sending the last basis vector to v/|v|."""
    q = v/np.linalg.norm(v)
    X = tangent(q[:4])
    return np.eye(5)+X+X@X/(1+q[-1])


def subgroup(U):
    """Extract h from exp(X)h with X horizontal at identity."""
    return frame(U[:, 4]).T@U


class BV(TestCase):
    def test_curvature(self):
        # A = a^{-1} da in the exponential section is dn-[n,dn]/2+...
        z = gr["variables"](14, 0)[0]
        pairs = [(i, 4) for i in range(4)]
        alpha = skew(z[:4], pairs)
        omega = skew(z[4:8], pairs)
        h = skew(z[8:], combinations(range(4), 2))
        c = add(alpha, h, neg(omega))
        dc_frame = add(mul(c, c), neg(mul(alpha, c)), neg(mul(c, alpha)))
        # pr_h(s A) = -pr_h(alpha^2), since d(s n) has only m output at 0.
        actual = proj(add(dc_frame, mul(alpha, alpha)))
        result = proj(add(mul(h, h), mul(omega, omega)))
        self.assertEqual(actual, result)
        self.assertNotEqual(actual, proj(mul(h, h)))
        self.assertNotEqual(actual, proj(dc_frame))
        for row in actual:
            for cell in row:
                self.assertTrue(all(not (mask & 15) for mask, _ in cell))
        print("SO(4) curved ghost terms", sum(map(len, sum(actual, []))))

    def test_velocity(self):
        rng = np.random.default_rng(191)
        K = rng.normal(size=(4, 4))
        L = np.zeros((5, 5))
        L[:4, :4] = K-K.T
        h = expm(L)
        X = tangent(rng.normal(size=4))
        A = rng.normal(size=(5, 5))
        Y = A-A.T
        v0, v1 = rng.normal(size=(2, 5))
        target = Y.copy()
        target[:, 4] = target[4, :] = 0
        errors = []
        for R in (50., 100., 200., 400.):
            U = expm(X/R)@h
            p = np.array([0, 0, 0, 0, R+.5])
            q = np.array([0, 0, 0, 0, R-.7])
            W0, W1 = tangent(v0[:4]/p[4]), tangent(v1[:4]/q[4])

            def velocity(s, compensate):
                x = frame(p+s*v0).T@expm(s*Y)@U@frame(q+s*v1)
                if compensate:
                    x = U+s*(Y@U-W0@U+U@W1)
                return subgroup(x)

            t = 1e-6
            d, check = [(velocity(t, b)-velocity(-t, b))@h.T/(2*t)
                        for b in (False, True)]
            np.testing.assert_allclose(d, check, atol=1e-8)
            errors.append(np.linalg.norm(d-target))
            # The order-R scalar motion has no unbroken component.
            b = v0-W0@p
            np.testing.assert_allclose(b[:4], 0, atol=1e-13)
            self.assertAlmostEqual(b[4], v0[4])
        np.testing.assert_allclose(np.array(errors[:-1])/errors[1:], 2., atol=.1)
        print("projected velocity errors", errors)


if __name__ == "__main__":
    main()
