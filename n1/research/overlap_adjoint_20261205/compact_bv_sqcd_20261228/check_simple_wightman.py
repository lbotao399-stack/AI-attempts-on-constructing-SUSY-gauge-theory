"""Finite tests for the local continuation and line jets in simple_wightman.md."""
from itertools import product
import unittest

import numpy as np
import sympy as sy


def boost(z, beta, n):
    c, s = np.cosh(beta), np.sinh(beta)
    t, x = z[0], z[1:]
    u = n@x
    return np.r_[c*t-s*u, x+n*((c-1)*u-s*t)]


def margin(z):
    return z[0].imag-np.linalg.norm(z[1:].imag)


def adjacent(gaps, j):
    g = gaps.copy()
    if j:
        g[j-1] += g[j]
    if j+1 < len(g):
        g[j+1] += g[j]
    g[j] *= -1
    return g


def square(z):
    return z[0]*z[0]-z[1:]@z[1:]


class TestContinuation(unittest.TestCase):
    def test_local_germs(self):
        rng = np.random.default_rng(4321)
        for j in range(5):
            for trial in range(16):
                n = rng.normal(size=3)
                n /= np.linalg.norm(n)
                xi = np.r_[(-1)**trial*(1-2.**(-1-trial)), n]
                self.assertLess(square(xi), 0)
                gaps = rng.normal(size=(5, 4))+1j*rng.normal(size=(5, 4))
                gaps[:, 0].imag = 1+np.linalg.norm(gaps[:, 1:].imag, axis=1)
                gaps[j] = xi
                swap = adjacent(gaps, j)
                points = np.vstack([np.zeros(4), np.cumsum(gaps, axis=0)])
                points[[j, j+1]] = points[[j+1, j]]
                np.testing.assert_allclose(swap, np.diff(points, axis=0), atol=1e-13)
                for g, sign in [(gaps, 1), (swap, -1)]:
                    for alpha in (.0001, .003, .03):
                        beta = -1j*alpha*sign
                        image = np.stack([boost(z, beta, n) for z in g])
                        self.assertGreater(min(map(margin, image)), 0)
                        self.assertLess(margin(boost(g[j], -beta, n)), 0)
                        for z, w in zip(g, image, strict=True):
                            self.assertLess(abs(square(z)-square(w)), 2.e-13)
                        # For imaginary time the same continuation is a real
                        # Euclidean rotation through angle -alpha*sign.
                        x = rng.normal(size=4)
                        y = boost(np.r_[1j*x[0], x[1:]], beta, n)
                        angle = -alpha*sign
                        self.assertAlmostEqual(y[0]/1j, x[0]*np.cos(angle)-np.sin(angle)*(n@x[1:]))
                        self.assertAlmostEqual(n@y[1:], x[0]*np.sin(angle)+np.cos(angle)*(n@x[1:]))
        print("160 ordered and exchanged configurations at three boost sizes")

    def test_parity(self):
        for spins in product((0, 1), repeat=6):
            factor = np.prod([(-1)**b for b in spins])
            self.assertEqual(factor, 1 if sum(spins) % 2 == 0 else -1)
            # Adjacent graded swaps are involutions and satisfy the braid.
            def word(order):
                s, w = 1, list(spins)
                for j in order:
                    a, b = w[j:j+2]
                    s *= (-1)**(a*b)
                    w[j], w[j+1] = b, a
                return s, w
            self.assertEqual(word([3, 3]), (1, list(spins)))
            self.assertEqual(word([1, 2, 1]), word([2, 1, 2]))

    def test_spatial_jets(self):
        # Six directions of the same exact energy, invisible to time-only
        # interpolation at x=0. Second spatial derivatives separate them.
        p = [(a, b, c) for a, b, c in product((-1, 0, 1), repeat=3)
             if a*a+b*b+c*c == 1]
        for r, rank in enumerate((1, 4, 6)):
            exponents = [k for k in product(range(r+1), repeat=3) if sum(k) <= r]
            A = sy.Matrix([[a**i*b**j*c**k for a, b, c in p] for i, j, k in exponents])
            self.assertEqual(A.rank(), rank)
        # Independent jets per slot, including the diagonal p1=p2.
        self.assertEqual(sy.kronecker_product(A, A).rank(), 36)


if __name__ == "__main__":
    unittest.main()
