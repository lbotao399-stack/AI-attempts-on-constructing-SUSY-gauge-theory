"""Algebraic and numerical tests for higgs_center.md."""
from itertools import combinations, permutations
from math import comb, pi
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre

Model = run_path(str(Path(__file__).with_name("squark_spectra.py")))["Model"]


def hodge():
    planes = list(combinations(range(4), 2))
    e = np.eye(6)
    a, b = e[:3].T, e[[5, 4, 3]].T*[1, -1, 1]
    return planes, (a+b)/np.sqrt(2), (a-b)/np.sqrt(2)


def wedge(R):
    edges, _, _ = hodge()
    return np.array([[R[i, p]*R[j, q]-R[i, q]*R[j, p] for p, q in edges]
                     for i, j in edges])


def invariant(C):
    _, plus, minus = hodge()
    return np.linalg.det(plus.T@C@minus)


def orbit_from_su(masses, c):
    # Extract odd multiplicities of compressed diagonal, allowing overlaps.
    values, counts = np.unique(np.round(masses, 12), return_counts=True)
    diag = np.repeat(values, counts % 2)/2
    pairs = np.repeat(values, counts//2)
    assert len(diag) == c-1 and len(pairs) == c*(c-1)//2
    # Invert normalized derivative to find all but the last coefficient.
    poly = np.r_[np.poly(diag)*c/np.arange(c, 0, -1), 0.]
    p = np.zeros(c+1)
    for r in range(1, c):
        p[r] = -r*poly[r]-sum(poly[i]*p[r-i] for i in range(1, r))
    p[c] = (2*np.sum(pairs**c)
            -sum(comb(c, i)*p[i]*p[c-i] for i in range(1, c)))/(2*c-2**c)
    poly[c] = -(p[c]+sum(poly[i]*p[c-i] for i in range(1, c)))/c
    return np.sort(np.roots(poly))


class Center(TestCase):
    def test_abel_inversion(self):
        # Abel integral directly on a finite atomic counting measure.
        x = np.array([.01, .22, .35, 1.4, 1.4, 3.9])
        for y in [.009, .16, .47, 1.4, 1.8, 5.]:
            def fun(z):
                return np.dot(x*x, np.sqrt(np.maximum(z-x, 0.)))
            total = 0.
            # z=y-u^2 removes the terminal square root.
            pts = [0.]+sorted(set(np.sqrt(y-x[x < y])))+[np.sqrt(y)]
            for a, b in zip(pts, pts[1:]):
                total += 2*quad(lambda u: fun(y-u*u), a, b, epsabs=1.e-12,
                                epsrel=1.e-11, limit=100)[0]
            target = pi/2*np.dot(x*x, np.maximum(y-x, 0.))
            self.assertAlmostEqual(total, target, places=9)

    def test_determinant(self):
        x = np.array([.3, 2., 7.])
        h = x/(2*np.sqrt(x+.36))
        # A discrete one-radius h for testing reconstruction.
        coeffs = np.polynomial.polynomial.polyfit(
            np.arange(4), [np.prod(1+t*h) for t in range(4)], 3)
        v = np.sort(-1/np.polynomial.polynomial.polyroots(coeffs))
        np.testing.assert_allclose(2*v*v+2*v*np.sqrt(v*v+.36), x, atol=2.e-12)
        # Also integrate one compact radial test in momentum.
        p, w = roots_legendre(60)
        p = p+1
        A = np.array([np.dot(w, p*p*z/(2*np.sqrt(z+p*p))) for z in x])
        self.assertTrue(np.all(np.diff(A) > 0))
        rng = np.random.default_rng(49375)
        sample = rng.normal(size=(80000, 3))**2@A
        for t in (1., 2., 3.):
            mean = np.exp(-t*sample/2)
            predicted = np.prod(1+t*A)**(-.5)
            self.assertLess(abs(mean.mean()-predicted), 6*mean.std()/np.sqrt(len(sample)))

    def test_pair_reconstruction(self):
        for c in range(3, 8):
            m = Model("SU", c, 2*c)
            # Include equally spaced entries with repeated sums.
            for x in (np.arange(1., c+1)/c, (np.arange(1., c+1)/c)**1.7):
                rec = orbit_from_su(m.masses(x), c)
                np.testing.assert_allclose(rec, x, atol=2.e-7)
        for c in range(3, 16):
            edges = list(combinations(range(c), 2))
            incidence = np.array([np.eye(c)[i]+np.eye(c)[j] for i, j in edges])
            proj = incidence@np.linalg.pinv(incidence)
            explicit = (incidence@incidence.T-2/(c-1))/(c-2)
            np.testing.assert_allclose(proj, explicit, atol=2.e-14)
            if c in [3, 4]:
                count = sum(np.allclose(proj[np.ix_(p, p)], proj)
                            for p in permutations(range(len(edges))))
                self.assertEqual(count, 6 if c == 3 else 48)

    def test_hodge_information(self):
        edges, plus, minus = hodge()
        gram = np.array([1., 2., 3., 5.])
        other = gram.sum()/2-gram
        rng = np.random.default_rng(515)
        values = []
        for x in (gram, other):
            v = np.array([(x[i]+x[j])/2 for i, j in edges])
            values.append(v)
            M = np.diag(v)
            target = 15/64 if x[0] == 1 else -15/64
            self.assertAlmostEqual(invariant(M), target)
            for C in (M, np.diag(v/(2*np.sqrt(v+1.)))):
                self.assertGreater(invariant(C)*target, 0)
                for _ in range(20):
                    R = np.linalg.qr(rng.normal(size=(4, 4)))[0]
                    for sign in (1., -1.):
                        U = wedge(R*[sign, 1., 1., 1.])
                        self.assertAlmostEqual(invariant(U@C@U.T), invariant(C))
            self.assertAlmostEqual(np.linalg.norm(plus.T@minus), 0.)
        np.testing.assert_allclose(np.sort(values[0]), np.sort(values[1]))
        self.assertFalse(np.allclose(gram, np.sort(other)))
        print("two O(4) Gram lists", gram, np.sort(other))
        print("common masses squared", np.sort(values[0]), "Hodge readings 15/64, -15/64")


if __name__ == "__main__":
    main()
