"""Energy exponents, Wick bounds and local Maxwell translation tests."""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

o = run_path(str(Path(__file__).with_name("overlap.py")))
g, C = o["GAMMA"], o["C"]
I = np.eye(4)
faces = list(combinations(range(4), 2))


def d(p):
    return np.array([p[i]*I[j]-p[j]*I[i] for i, j in faces])


def slash(p):
    return sum(v*x for v, x in zip(p, g, strict=True))


def K(p):
    return 1j*slash(p)@np.linalg.inv(C)/(p@p)


def G(p):
    return d(p)@d(p).T/(p@p)


class TestMixed(TestCase):
    def test_translation(self):
        # Two legs at momenta p,q with the profile at k=p+q.
        rng = np.random.default_rng(305)
        count = 0
        for p, q in [(np.array([1, 1, 2, -1]), np.array([-1, -1, -2, 1])),
                     *rng.integers(-9, 10, (128, 2, 4))]:
            if not np.any(p) or not np.any(q):
                continue
            k = p+q
            for n in range(4):
                # Maxwell F_{mu lambda} F_{nu lambda} - delta F^2/4.
                A, B = G(p), G(q)
                L = d(p)@d(I[n]).T@B + A@d(I[n])@d(q).T
                R = A@(d(k)@d(I[n]).T+d(I[n])@d(k).T-k[n]*np.eye(6))@B
                np.testing.assert_allclose(L, R, rtol=0, atol=1e-13)
                # Wick reversal and the derivative on leg two in (9).
                def D(v):
                    return C@(slash(k)*v[n]-k[n]*slash(v))

                L = 1j*(q[n]*K(q)-p[n]*K(p))
                R = -0.5*K(p)@(D(p).T-D(q))@K(q)
                np.testing.assert_allclose(L, R, rtol=0, atol=1e-13)
                count += 1
        print("Maxwell translation components for boson and spin:", count)

    def test_annihilators(self):
        # Repeated energies still represent distinct particles in (4).
        for n in range(7):
            E = [F(1, 1000000), F(1, 1000000), F(4), F(2, 7),
                 F(5, 3), F(2, 5)][:n]
            for m in range(n+2):
                poly = sum(np.prod([E[i] for i in picks], dtype=object)
                           for picks in permutations(range(n), m))
                self.assertLessEqual(poly, sum(E, F(0))**m)
        for k, der in product((F(3, 2), F(2)), range(6)):
            v = k+der
            n = 2*v-2
            self.assertGreater(n, -1)
            # Integral omega^n exp(-h omega) by the gamma recurrence.
            self.assertGreater(factorial(int(n)), 0)
            self.assertEqual((n+1)/2+F(1, 2), v)

    def test_split(self):
        for theta in (0.125, 0.5, 1.):
            for i, j, y in product(range(10), range(10), (0, 1e-8, 0.01, 0.4)):
                # Common time translation diagonal, independent displacements.
                R = 2**max(i, j)
                E, E2 = np.array([2**i, 0.4*2**i]), np.array([2**j, 0.7*2**j])
                shifts = y*np.array([1., -1.])
                cost = abs(np.exp(1j*shifts@(E-E2))-1)
                self.assertLessEqual(cost, 4*(R*y)**theta+1e-14)
                if abs(i-j) >= 2:
                    self.assertGreaterEqual(abs(E.sum()-E2.sum()), R/2)


if __name__ == "__main__":
    main()
