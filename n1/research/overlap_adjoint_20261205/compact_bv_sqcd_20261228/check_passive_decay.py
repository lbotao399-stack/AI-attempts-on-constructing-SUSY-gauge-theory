"""Finite tests for passive_decay.md and passive_measured.md.

The transports below use genuine box residues, spin seams and orthogonal
adjoint matrices. They test the displacement identity and its signs, not the
nonlinear integration or the one-loop estimate supplied by the parent.
"""
from fractions import Fraction as Q
from functools import reduce
from math import pi
from unittest import TestCase, main

import numpy as np


def boxes(L, m):
    x = np.arange(-(L//2), L//2+1)
    weights = reduce(np.convolve, [np.ones(L)/L]*m)
    return np.arange(m*x[0], m*x[-1]+1), weights


def lift(n, L, m, rng):
    delta, weights = boxes(L, m)
    # A one-dimensional section with the other displacements summed.
    # Each displacement is a separate path even when its endpoint repeats.
    a = np.zeros((n, len(delta), n*L, 3, 3))
    b = np.zeros_like(a)
    for i in range(n):
        for h, (d, p) in enumerate(zip(delta, weights)):
            k, z = divmod(L*i+d, n*L)
            U, _ = np.linalg.qr(rng.normal(size=(3, 3)))
            U[:, 0] *= np.sign(np.linalg.det(U))
            a[i, h, z] = p*U
            b[i, h, z] = (-1.)**k * p*U
    return a, b, delta, weights


def proj(K, inp):
    return np.einsum("idzab,zb->ia", K, inp)


def sample(n):
    return np.cos(pi*np.arange(n)/n)


class Decay(TestCase):
    def test_profile_difference(self):
        rng = np.random.default_rng(976)
        levels, L = [2, 6, 18, 54], 3
        steps = [lift(n, L, m, rng) for n, m in zip(levels[:-1], [7, 4, 3])]
        D = rng.normal(size=(levels[-1], 3))
        actual = D*sample(levels[-1])[:, None]
        differences = []
        for n, (A, B, delta, weights) in reversed(list(zip(levels, steps))):
            np.testing.assert_allclose([sum(weights[delta % L == i]) for i in range(L)],
                                       np.ones(L)/L, atol=1.e-15)
            value = proj(B, D*sample(L*n)[:, None])-proj(A, D)*sample(n)[:, None]
            direct = np.zeros_like(value)
            for i in range(n):
                for h, d in enumerate(delta):
                    z = (L*i+d) % (L*n)
                    direct[i] += A[i, h, z]@D[z]*(np.cos(pi*(L*i+d)/(L*n))
                                                  - np.cos(pi*i/n))
            np.testing.assert_allclose(value, direct, atol=1.e-14)
            lip = pi*np.dot(weights, abs(delta))/(L*n)
            self.assertLessEqual(max(np.linalg.norm(value, axis=1)),
                                 lip*max(np.linalg.norm(D, axis=1))+1.e-14)
            differences.append(value)
            actual = proj(B, actual)
            D = proj(A, D)
        prediction = differences[0]
        for (_, B, _, _), r in zip(reversed(steps[:-1]), differences[1:]):
            prediction = proj(B, prediction)+r
        np.testing.assert_allclose(actual-D*sample(levels[0])[:, None], prediction, atol=1.e-14)
        self.assertGreater(np.linalg.norm(prediction), 1.e-5)

    def test_relative_power(self):
        # beta slope 3/pi^2 from x slope 11/(3*pi^2) and factor 9/11.
        rate = -2/(Q(11, 3)*Q(9, 11))
        self.assertEqual(rate, Q(-2, 3))
        self.assertEqual(rate+Q(1, 2), Q(-1, 6))
        self.assertEqual(rate+Q(1, 2)-1, Q(-7, 6))
        # Actual last-slot bound with a 1/4 loss.
        action = Q(1, 2)-Q(5, 2)+Q(1, 4)
        self.assertEqual(action, Q(-7, 4))
        self.assertLess(action, -1)
        self.assertLess(Q(2, 3)+action, 0)
        self.assertEqual(-Q(4, 5)*Q(1, 6), Q(-2, 15))
        for p in range(1, 12):
            self.assertEqual(p*(rate+Q(1, 2))-p, -Q(7*p, 6))

    def test_endpoint_comparison(self):
        # Rounding and the collar-end shift do not change the log slope
        # in this finite model of (1) and (6) of Deletion product.
        j = np.arange(1, 5000)
        l = np.log(3.)*(8+(j >= 45)*2+(j >= 700)*4)
        x = np.r_[65., 65.+np.cumsum(11*l/(3*pi*pi))]
        beta = (9*x+2*x[0])/11
        beta[-1] += .65
        wave = np.sin(j)/x[1:]
        waves = np.r_[.03, wave]
        increments = -2*l/(pi*pi*beta[1:])+(waves[:-1]-waves[1:])/2
        y = x[-1]
        self.assertLess(max(abs(increments)), .25)
        for i in [0, 1, 47, 234, 698, 703, 2002, len(l)-1, len(l)]:
            total = np.log1p(increments[i:]).sum()
            err = total+2/3*np.log(y/x[i])
            self.assertLess(abs(err), .3)
            np.testing.assert_allclose((increments[i:]+2*l[i:]/(pi*pi*beta[1+i:])).sum(),
                                       (waves[i]-waves[-1])/2, atol=1.e-14)

    def test_displacement_sum(self):
        # Test the geometric majorant with arbitrary varying ratios >= 3.
        rng = np.random.default_rng(218)
        m = np.r_[1., np.cumprod(rng.integers(3, 16, size=94).astype(float))]
        for alpha in (.1, .5, 1.):
            for rho in (alpha/6, alpha/3):
                for s in range(len(m)):
                    value = np.sum((m[s:]/m[s])**rho*m[s:]**(-alpha+rho))
                    self.assertLessEqual(value, m[s]**(-alpha+rho)/(1-3**(-alpha+2*rho)))


if __name__ == "__main__":
    main()
