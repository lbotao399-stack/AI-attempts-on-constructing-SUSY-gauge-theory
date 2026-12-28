"""Exact cancellation and cone checks plus finite Hilbert fibers."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
import sympy as sp

ov = run_path(str(Path(__file__).with_name("overlap.py")))
gamma, c = ov["GAMMA"], ov["C"]


def weights(k):
    b = {}
    for m in range(k):
        for p in range(m+1):
            i = 1+2*p
            b[i] = b.get(i, F(0))+F((-1)**p*comb(m, p), 2**m)
    return b


def pair(x, y):
    return x@y+y@x


class Charges(TestCase):
    def test_times(self):
        for k in (1, 2, 3, 6, 15, 30, 75, 150):
            b = weights(k)
            self.assertEqual(sum(b.values()), 1)
            for odd in range(1, k, 2):
                self.assertEqual(sum(v*i**odd for i, v in b.items()), 0)
            for x in (F(0), F(1, 3), F(7, 11), F(11, 12), F(1)):
                self.assertGreaterEqual(sum(v*x**(i-1) for i, v in b.items()), 1)
        for K in range(1, 101):
            step = F(1, 5*K)
            self.assertLessEqual(3-15*K*step, 0)
            self.assertEqual(-F(2, 5)+step*K, -F(1, 5))

    def test_measure(self):
        e, p = sp.symbols("E p", real=True)
        self.assertEqual(sp.expand((e+p)*(e-p)**2+(e-p)*(e+p)**2-2*e*(e**2-p**2)), 0)
        self.assertEqual(sp.expand(p*((1+p)**2-(1-p)**2)), 4*p**2)

    def test_gap_order(self):
        count = 0
        for m in range(64):
            for n in range(2, 2*m+3):
                gaps = list(range(1, n))
                if n == 2*m+2:
                    gaps.remove(m+1)
                    gaps.insert(0, m+1)
                for i, j in enumerate(gaps):
                    self.assertTrue(i == 0 or min(j, n-j) <= m)
                    count += 1
                self.assertEqual(sorted(gaps), list(range(1, n)))
        print("Verified", count, "ordered cuts and the odd sums through k=150")

    def test_spin_and_adjoint(self):
        S = (c@gamma[3])[:2, 2:]
        t = [(g@np.linalg.inv(c))[:2, 2:] for g in gamma]
        self.assertTrue(np.array_equal(t[3]@S.T, np.eye(2)))
        sigma = np.array([1j*v@S.T for v in t[:3]])
        for i in range(3):
            self.assertTrue(np.array_equal(sigma[i], sigma[i].conj().T))
            for j in range(3):
                self.assertTrue(np.array_equal(pair(sigma[i], sigma[j]),
                                               2*int(i == j)*np.eye(2)))
        # Two CAR annihilators. Mix by the positive square root on a fiber.
        u = np.array([[0., 1], [0, 0]])
        ann = np.array([np.kron(u, np.eye(2)), np.kron(np.diag([1, -1]), u)])
        a = 4
        for E, p in [(3, [1, 2, 2]), (5, [3, -4, 0]), (2, [0, 0, 0]),
                     (0, [0, 0, 0]), (9, [2, 2, -3]), (10, [0, 10, 0])]:
            mom = sum(r*v for r, v in zip(p, sigma, strict=True))
            mat = a*(E*np.eye(2)+mom)
            val, bas = np.linalg.eigh(mat)
            self.assertGreaterEqual(min(val), -1e-12)
            w = (bas*np.sqrt(np.maximum(val, 0)))@bas.conj().T
            q = np.einsum("ij,jab->iab", w, ann)
            qbar = -np.einsum("ij,jab->iab", np.linalg.inv(S), q.conj().transpose(0, 2, 1))
            right = -a*(E*t[3]+1j*sum(r*v for r, v in zip(p, t[:3], strict=True)))
            for i in range(2):
                for j in range(2):
                    self.assertTrue(np.allclose(pair(q[i], q[j]), 0))
                    self.assertTrue(np.allclose(pair(qbar[i], qbar[j]), 0))
                    self.assertTrue(np.allclose(pair(q[i], qbar[j]), right[i, j]*np.eye(4)))
                    self.assertTrue(np.allclose(pair(q[i], q[j].conj().T), mat[i, j]*np.eye(4)))


if __name__ == "__main__":
    main()
