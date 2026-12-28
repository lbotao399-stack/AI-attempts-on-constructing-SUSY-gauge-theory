"""Finite checks for passive_rate.md, including Gaussian connected terms."""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
import sympy as sp

here = Path(__file__).parent
gr = run_path(str(here/"graded.py"))
gam = np.array(run_path(str(here/"overlap.py"))["GAMMA"])


def wick(p, z):
    value = 0
    for (k,), a in sp.Poly(p, z).terms():
        if k % 2 == 0:
            value += a*(factorial(k)//(2**(k//2)*factorial(k//2)))
    return sp.expand(value)


def flat(p):
    a = np.sum(1-np.cos(p))-1
    s = np.sin(p)
    return .5*(np.eye(4)+(a*np.eye(4)+1j*np.einsum("a,abc->bc", s, gam))
               /np.sqrt(a*a+s@s))


class Rates(TestCase):
    def test_raw_flat_projection(self):
        np.testing.assert_allclose(flat(np.zeros(4)), 0)
        for v in np.eye(4):
            # Charge plus is even at the origin. It lacks both a value and a
            # linear spinor reading. The opposite chirality remains first order.
            d = flat(.001*v)
            np.testing.assert_allclose(d[:2, :2], (.001**2/4)*np.eye(2),
                                       atol=3.e-14, rtol=0)
            p = flat(-.001*v)
            np.testing.assert_allclose(d[:2, :2], p[:2, :2])
            np.testing.assert_allclose(d[:2, 2:], -p[:2, 2:])

    def test_conditional_signs(self):
        (tag, ext, i, j, k), (z, ) = gr["variables"](5, 1)

        def gaussian(poly):
            out = gr["Poly"]()
            for (mask, (power,)), val in poly.items():
                if power % 2:
                    continue
                coef = comb(power, power//2)*factorial(power//2)//(2**(power//2))
                key = mask, (0,)
                out[key] = out.get(key, 0)+coef*val
            return gr["Poly"]((key, v) for key, v in out.items() if v)

        mark = tag*ext*(3*z+4*z*z)
        unmarked = i*j*(2*z+5*z*z)
        one = gr["unit"](1)
        numerator = gaussian((mark+unmarked).exp(1, 2))
        normalized = numerator*(one-gaussian(unmarked))
        value = 3*2+4*5*(3-1)
        self.assertEqual(normalized, one+4*tag*ext+value*tag*ext*i*j)
        direct = (i+ext)*(j+2*ext)*(k-3*ext)-i*j*k
        self.assertEqual(direct, ext*(j*k-2*i*k-3*i*j))
        # The unmarked factor is integrated in the very same Gaussian.
        self.assertNotEqual(gaussian(mark*unmarked), gaussian(mark)*gaussian(unmarked))

    def test_stationary_jets(self):
        t, b, z = sp.symbols("t b z")
        # Check conditional Gaussian expansion against the classical tree.
        for a, c, d, j, k in [(3, -2, 4, 2, 1), (1, 0, -1, -1, 3), (0, 1, 0, 3, 1)]:
            x = b+z
            v = a*t*x+c*t**2*x**2+d*t**3*x**3
            p = -j*x**3/3
            r = -k*x**4/4+p**2/2
            den = [1, wick(p, z), wick(r, z)]
            num = sp.Poly(sp.expand(v*(1+t*p+t*t*r)), t)
            mean = [0]
            for n in range(1, 4):
                m = wick(num.nth(n), z)
                m -= sum(mean[n-h]*den[h] for h in range(1, min(n, 2)+1))
                mean.append(sp.expand(m))
            target = (a, c-a*j, d-2*c*j+a*(2*j*j-k))
            for n, q in enumerate(target, 1):
                self.assertEqual(sp.Poly(mean[n], b).nth(n), q)
            self.assertEqual(sp.Poly(mean[2], b).nth(0), c-a*j)
            self.assertEqual(sp.Poly(mean[3], b).nth(2), 0)

    def test_finite_rates(self):
        # Multiplication by sqrt(L) has already been made on both lists.
        L, q = 3**6, 3**3
        g = [F(1), F(2), F(-3), F(1)]
        scaled = []
        for n in range(18):
            scaled.append(q**n*sum(map(abs, g)))
            a, b, c, d = g
            g = [3*a/L, 2*b/L**2+a, 7*c/L**4+a+b, 4*d/L+a]
        self.assertLess(scaled[-1], F(1, 10**10))
        # Ascent with generated errors. Compare an exact quotient at a fixed
        # level to the separately accumulated inverse-weighted increments.
        amp, denom = F(0), F(1)
        beta = 998701
        series = F(0)
        for m in range(1, 13):
            mu = (1+F(m, beta))/q
            err = F((-1)**m, beta*L**(m-1))
            amp = mu*amp+err
            denom *= mu
            series += err/denom
            self.assertEqual(series, amp/denom)
        self.assertLess(abs(series), F(q+2, beta))

    def test_interval_restarts(self):
        # Each subinterval has its own top comparison and the same actual
        # scalar transports. Test the variation-of-constants identity in (8).
        mu = [1+F((-1)**i*i, 20000) for i in range(1, 25)]
        for l in range(len(mu)):
            prod = F(1)
            total = F(1)
            for r in range(l, len(mu)):
                total += prod*(mu[r]-1)
                prod *= mu[r]
                self.assertEqual(total, prod)
                self.assertLess(abs(prod-1), F(1, 7))


if __name__ == "__main__":
    main()
