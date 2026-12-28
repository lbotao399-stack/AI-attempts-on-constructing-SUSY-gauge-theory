"""Independent polynomial integral, group volume and sampling checks of mesons.md."""
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np
import sympy as sp

data = run_path(str(Path(__file__).with_name("mesons.py")))
mixture = data["mixture"]
ScalarLaw = data["ScalarLaw"]


def hankel(n, f, v, extra=0):
    """Integrate (6), with pi^(n(n-1)/2) stripped, inserting c^extra."""
    a, c = f-n, sp.Symbol("c")

    def elem(i, j):
        return sum(sp.Rational(comb(a, h)*factorial(a+h+i+j), (2*v)**(a+h+i+j+1))
                   * c**(a-h) for h in range(a+1))

    d = sp.Matrix(n, n, lambda i, j: elem(int(i), int(j))).det(method="berkowitz")
    denom = prod(factorial(j) for j in range(n))
    return sum(coef*sp.Rational(factorial(j+extra), denom*(n*v)**(j+extra+1))
               for (j,), coef in sp.Poly(d, c).terms())


def mixture_moment(n, f, v, extra):
    a = f-n
    value = 0
    for lam, weight in mixture(n, f):
        p = n*a-sum(lam)
        value += weight * F(factorial(p+extra), factorial(p)*(n*v)**extra)
    return F(value, n**(n*a+1)*2**(n*f+n*a)*v**(2*n*f-n*n+1))


def volume(n, special):
    p = sp.pi
    v = (2**sp.Rational(n*n, 2) * (2*p)**(n*(n+1)//2)
         / prod(factorial(j) for j in range(n)))
    return v * sp.sqrt(n)/(2*p*sp.sqrt(2)) if special else v


def gamma(n, f):
    return sp.pi**(n*(n-1)//2)*prod(factorial(f-i-1) for i in range(n))


class Mesons(unittest.TestCase):
    def test_partitions_vs_hankel_determinants(self):
        for n, f in [(2, 2), (2, 5), (3, 3), (3, 4), (3, 6), (4, 5), (5, 7)]:
            items = mixture(n, f)
            self.assertEqual(len(items), comb(f, n))
            self.assertTrue(all(isinstance(w, int) and w > 0 for _, w in items))
            for extra in (0, 1, 2):
                v = 1+extra*5
                self.assertEqual(hankel(n, f, v, extra), mixture_moment(n, f, v, extra))

    def test_group_constants(self):
        pi, v = sp.pi, 16
        for n in range(1, 9):
            # U(n) at f=n admits both the orbit and the Gram derivation.
            orbit = volume(n, False)*(pi/(2*v))**(n*n)
            gram = (2**sp.Rational(2*n*n+n, 2)
                    * (pi**(n*n)/gamma(n, n))**2 * gamma(n, n)/(2*v)**(n*n))
            self.assertEqual(sp.simplify(orbit-gram), 0)
            # U(1) with n pairs by direct common squared-radius integration.
            direct = (2*sp.sqrt(2)*(pi**n/factorial(n-1))**2
                      * factorial(2*n-2)/(2*v)**(2*n-1))
            self.assertEqual(sp.simplify(direct - 2*sp.sqrt(2)*(pi**n/gamma(1, n))**2
                                         * gamma(1, 2*n-1)/(2*v)**(2*n-1)), 0)
        # SU(2) single pair, from the original real unit sphere and common phase.
        self.assertEqual(volume(1, True), 1)
        self.assertEqual(volume(2, True)*pi/(2*v), 8*pi**3/v)

    def test_sampling(self):
        # Deterministic diagnostics only. The proof of the law is analytic.
        for n, f, special in [(2, 1, True), (3, 2, True), (2, 2, True),
                              (3, 4, True), (2, 6, True), (3, 3, False), (1, 4, False)]:
            v, num = 16, 900
            law = ScalarLaw(n, f, v, special=special, seed=647)
            radial, center, detroot = [], [], []
            for _ in range(num):
                q, anti = law.draw()
                a, b = q @ q.conj().T, anti.conj().T @ anti
                delta = np.trace(a-b).real/n if special else 0
                self.assertLess(np.linalg.norm(a-b-delta*np.eye(n)), 1.e-12)
                radial.append(v*np.trace(a+b).real)
                center.append(abs(delta))
                if f < n:
                    detroot.append(abs(np.linalg.det(anti @ q)))
                if f >= n:
                    small = np.linalg.eigvalsh(b if delta > 0 else a)
                    masses = np.linalg.svd(anti @ q, compute_uv=False)**2
                    target = np.sort(small*(small+abs(delta)))[::-1]
                    np.testing.assert_allclose(masses[:n], target, atol=1.e-12)
            shape = law.shape
            self.assertLess(abs(np.mean(radial)-shape), 5*np.sqrt(shape/num))
            self.assertLess(abs(np.var(radial)-shape), 6*np.sqrt((2*shape**2+6*shape)/num))
            if special and f >= n:
                m0, m1, m2 = [float(hankel(n, f, v, k)) for k in range(3)]
                self.assertLess(abs(np.mean(center)-m1/m0),
                                6*np.sqrt((m2/m0-(m1/m0)**2)/num))
            if f < n:
                mean = factorial(f)/(2*v)**f
                self.assertLess(abs(np.mean(detroot)-mean), 6*mean*np.sqrt(f/num))


if __name__ == "__main__":
    unittest.main(verbosity=2)
