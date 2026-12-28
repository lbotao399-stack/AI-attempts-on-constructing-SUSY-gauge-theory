"""Exact finite checks for raw_singletons.md and raw_collisions.md.

One-dimensional polynomial profiles model the physical Taylor operation.
The large-field integration and the assumed schedule are not simulated.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, floor, prod
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

ext = run_path(str(Path(__file__).with_name("graded.py")))
zero = ext["Poly"]()
one = ext["unit"](0)


def sigma(k, p):
    if not p:
        raise ValueError("no positive-degree transport")
    return -1 if p >= 2 else -Q(k % 2, 2)


def degree(k, p):
    return -1 if k <= 1 else floor(k*Q(1, 2)+sigma(k, p))


def taylor(f, z):
    """Coefficients of f(z+h) in h, low to high."""
    return [sum(f[i]*comb(i, j)*z**(i-j) for i in range(j, len(f)))
            for j in range(len(f))]


def monomial(j, z):
    """Coefficients of (u-z)^j in u."""
    return [comb(j, i)*(-z)**(j-i) for i in range(j+1)]


def local(F, profiles, z, b):
    jets = [taylor(f, z) for f in profiles]
    return sum(prod(v[j] for j, v in zip(alpha, jets, strict=True))
               * F(*[monomial(j, z) for j in alpha])
               for alpha in product(*(range(min(len(v), b+1)) for v in jets))
               if sum(alpha) <= b)


def val(f, x):
    return sum(c*x**i for i, c in enumerate(f))


def sub(F, k, p, z):
    return lambda *fs: F(*fs)-local(F, fs, z, degree(k, p))


class Collisions(TestCase):
    def test_incidence(self):
        # Physical slots, raw and centered copies, and polarizations.
        theta, _ = ext["variables"](15, 0)
        x, r, c, u = theta[:3], theta[3:7], theta[7:11], theta[11:14]
        Jr = [r[1], -r[0], r[3], -r[2]]
        reservoir = sum(((c[i]+Q(1, 2)*r[i])*Jr[i] for i in range(4)), zero)
        polar = sum((u[i]*x[i] for i in range(3)), zero)
        mixed = sum((u[i]*Jr[i] for i in range(3)), zero)
        ans = polar.exp(0, 3)*(mixed+reservoir).exp(0, 7)
        for j in range(3):
            ans = ans.odd(11+j)
        expected = prod((x[i]+Jr[i] for i in range(3)), start=one)
        self.assertEqual(-ans, expected*reservoir.exp(0, 4))
        single = ext["Poly"]((key, v) for key, v in expected.items()
                             if (key[0] >> 3).bit_count() == 1)
        self.assertEqual(single, Jr[0]*x[1]*x[2]-Jr[1]*x[0]*x[2]+Jr[2]*x[0]*x[1])
        self.assertEqual(len(expected), 8)
        self.assertTrue(reservoir.exp(0, 4) != reservoir.exp(0, 3))
        self.assertEqual(reservoir.exp(0, 4), reservoir.exp(0, 5))

    def test_gap_and_parity(self):
        self.assertEqual(degree(2, 1), 1)
        self.assertEqual(degree(2, 2), 0)
        self.assertEqual(degree(2, 3), 0)
        gaps = set()
        for k in range(60):
            for copies in range(5):
                if k+copies < 2:
                    continue
                for p in range(max(1, 2*copies), 2*copies+3*k+1):
                    parity = (k-p) % 2
                    # Linear estimate before adding 4 for the children.
                    loss = -5 if p > 1 else (-4 if parity else -Q(9, 2))
                    self.assertEqual(loss+4, sigma(k, p))
                    a = 1+degree(k, p)
                    gap = a-Q(k, 2)-4-loss
                    self.assertGreaterEqual(gap, Q(1, 2))
                    gaps.add(gap)
        self.assertTrue({Q(1, 2), 1} <= gaps)
        self.assertEqual(1-1-sigma(2, 1), 0)  # constant subtraction fails

    def test_nested_terms(self):
        # One external slot, two successive joinings, different anchors.
        z, w = Q(-2, 9), Q(1, 3)

        def inner(f, g):
            return val(f, Q(1, 5))*val(g, Q(-1, 7))

        first = sub(inner, 2, 1, z)

        def outer(f, g, h):
            return first(f, g)*val(h, Q(1, 2))

        full = sub(outer, 3, 1, w)
        f, g, h = [3, 4, -2], [2, -1, 5], [1, -2, 0, 1]
        for k in range(3):
            for j in range(3):
                if k+j <= 1:
                    self.assertEqual(first(monomial(k, z), monomial(j, z)), 0)
        self.assertNotEqual(first([0, 1], [0, 1]), 0)
        self.assertNotEqual(full(f, g, h), 0)
        # The inner completion already annihilates all terms of total
        # degree <=1, even on jets at w. The outer correction is then zero.
        self.assertEqual(full(f, g, h), outer(f, g, h))
        # In degree two on the inner block its subtraction only has degree 0.
        inner2 = sub(inner, 2, 2, z)
        self.assertNotEqual(inner2([0, 1], [1]), 0)
        self.assertEqual(inner2([0, 1], [1]), Q(1, 5)-z)
        # A third physical point with vanishing jets at both anchors sees
        # the exact separated evaluations whenever an inner point does too.
        for F in [first, inner2]:
            def force(a, b, c):
                return F(a, b)*val(c, Q(1, 2))
            f = monomial(2, z)
            h = monomial(2, w)
            self.assertEqual(sub(force, 3, 1, w)(f, g, h), inner(f, g)*val(h, Q(1, 2)))

    def test_forcing_vs_linear(self):
        # Preserve the earlier term under linear transfer. Use a shifted
        # derivative on the new joining to check jets on differentiated tests.
        def F(f, g):
            return taylor(f, Q(2, 5))[1]*val(g, Q(-1, 3)) if len(f) > 1 else 0
        for p in [1, 2, 3]:
            a, b = degree(2, p)+1, degree(2, p)
            z = Q(1, 7)
            f, g = [2, 3, -4, 2], [4, -1, 1]
            if p == 1:
                self.assertEqual(local(F, [f, g], z, b), taylor(f, z)[1]*val(g, z))
            else:
                self.assertEqual(local(F, [f, g], z, b), 0)
            # Number of steps, positions and nonidentical rational transfers.
            terms = [sub(F, 2, p, Q(i, 12))(f, g) for i in range(8)]
            factors = [Q(1, 3+2*i) for i in range(8)]
            for cut in range(1, 8):
                parts = [F(f, g)]*cut+terms[cut:]
                recurrence = Q(0)
                for j in reversed(range(len(parts))):
                    recurrence = factors[j]*recurrence+parts[j]
                self.assertEqual(recurrence,
                                 sum(prod(factors[:j])*v for j, v in enumerate(parts)))
                self.assertEqual(a, 2 if p == 1 else 1)

    def test_different_ratios(self):
        rng = np.random.default_rng(59802)
        m = np.r_[1., np.cumprod(rng.integers(3, 10, 75).astype(float))]
        for k, p in [(0, 4), (1, 2), (2, 1), (3, 2), (14, 1), (21, 5)]:
            a = degree(k, p)+1
            xi, delta = .04, .1/(1+a)
            power = float(Q(k, 2)+sigma(k, p)-a)+2*xi+a*delta
            self.assertLess(power, -.25)
            for s in range(len(m)):
                self.assertLessEqual(np.sum((m[s:]/m[s])**power), 1/(1-3**(-.25)))


if __name__ == "__main__":
    main()
