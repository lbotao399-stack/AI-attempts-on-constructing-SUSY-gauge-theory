"""Finite recursions and sign checks, without a vacuum assumption."""
from fractions import Fraction as F
from math import log
from unittest import TestCase, main

import numpy as np


def scale(j, p, L):
    return L if j < p else L*3**((j-p)//7)


def mesh(p, i, n, L):
    side = 32*3**i
    out = [side]
    for j in range(n):
        side *= scale(j, p, L)
        out.append(side)
    return out


def e_coeff(y):
    return y/4


def r_model(p, j, x):
    # -log ratio divided by 3^(4j). The recursion is exact,
    # the oriented negative contribution is nonzero on part of [0,12].
    b = x
    prod = 1
    for k in range(j):
        slope = F(999+((p+k) % 3), 1000)
        b = slope*b-F(12+((p+k) % 5), 10)
        prod *= slope
    base = 1+F(1, 10)*(b-5)**2
    deriv = F(1, 5)*(b-5)*prod
    return base/81**j, deriv/81**j


def neg_loss(p, j):
    left = r_model(p, j, F(0))[0]
    right, dright = r_model(p, j, F(12))
    # Convex quadratic, with critical value 81^-j.
    low = F(1, 81**j) if dright >= 0 else right
    return e_coeff(left-low)


def integrated(p, j):
    # Simpson is exact for the quadratic on [2,12].
    lo, mid, hi = [r_model(p, j, F(x))[0] for x in (2, 7, 12)]
    return F(10, 6)*(lo+4*mid+hi)


class Energy(TestCase):
    def test_schedule(self):
        for k in range(1, 5):
            L = 3**k
            for K in (1, 2, 4, 17):
                for p in (0, K, 7*K):
                    i = k*K+7
                    self.assertEqual(mesh(p, i, 120, L),
                                     mesh(p+K, i-k*K, 120+K, L)[K:])
                    self.assertEqual(3**(4*(i-k*K))*L**(4*K), 3**(4*i))
                    self.assertNotEqual(mesh(p, i, 120, L),
                                        mesh(p, i-k*K, 120+K, L)[K:])

    def test_integrated_estimate(self):
        for j in range(1, 20):
            a = integrated(0, j)
            err = F(0)
            for m in range(1, j+1):
                for x in (F(2), F(21, 4), F(12)):
                    y = F(999+(m-1) % 3, 1000)*x-F(12+(m-1) % 5, 10)
                    self.assertTrue(1 < x-y < 2)
                    val, der = r_model(m-1, j-m+1, x)
                    short, _ = r_model(m, j-m, y)
                    self.assertEqual(val, short/81)
                    self.assertLessEqual(val*81,
                                         r_model(m, j-m, x)[0]+4*neg_loss(m, j-m))
                    self.assertEqual(e_coeff(der)*4, der)
                err += 40*neg_loss(m, j-m)/81**m
                self.assertLessEqual(a, integrated(m, j-m)/81**m+err)
            self.assertGreater(err, 0)
        print("48 matched meshes, 190 integrated estimates with both derivative signs")

    def test_pole_and_integrability(self):
        # u=-log(r)/V. For r=t^(2k), log is integrable but the absolute
        # derivative has a constant integral even on vanishing dyadic annuli.
        for k in range(1, 7):
            for v in (1, 3**4, 3**8):
                x = np.exp2(-np.arange(32))
                u = -np.log(x**(2*k))/v
                self.assertTrue(np.allclose(np.diff(u)*v, 2*k*log(2), atol=1e-12))
                self.assertLess(np.sum(u*x)*v, 4*k)


if __name__ == "__main__":
    main()
