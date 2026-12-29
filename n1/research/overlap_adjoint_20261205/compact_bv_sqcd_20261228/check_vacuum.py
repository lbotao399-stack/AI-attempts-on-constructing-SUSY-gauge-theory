"""Finite arithmetic checks for the variable-order vacuum comparison."""
from collections import Counter
from fractions import Fraction as F
from math import exp, log, pi
import unittest

import numpy as np


def schedule(p):
    j = [6]*(10+p)+[7]*7+[8]*10+[9]*6
    # Index 0 is the terminal level, and the step k -> k-1 uses j[k].
    h = [2**(r-6) for r in j]
    for i in range(1, len(j)):
        if j[i] != j[i-1]:
            h[i-1] = h[i]
    return j, h


def actual(p, i, n):
    j, h = schedule(p)
    order = j[:n+1]
    side = 32*3**(14+i)
    ratios = [3**(r-4) for r in order]
    levels = []
    for s in range(n+1):
        if s:
            side *= ratios[s]
        q = 32*3**(order[s]-2)
        assert side % q == 0 and (side//q) % 2
        levels.append((side, q, h[s], order[s], tuple(zip(ratios[s+1:], order[s+1:]))))
    return levels


def deficit(roots, V, t):
    """For a product of Blaschke factors in the unit disk, M=0."""
    val = np.asarray(t, dtype=float)*0
    for z, num in roots:
        val -= (num/V)*np.log(np.abs((t-z)/(1-z.conjugate()*t)))
    return val


class Checks(unittest.TestCase):
    def test_plateau(self):
        for p in (0, 1, 4, 31, 120):
            j, _ = schedule(p)
            for n in range(1, len(j)):
                for i in (2, 3, 7, 100):
                    self.assertEqual(actual(p, i, n), actual(p+1, i-2, n+1)[1:])
        # Naively advancing the terminal exponent on one fixed schedule fails.
        self.assertNotEqual(actual(0, 3, 19), actual(0, 1, 20)[1:])

    def test_residue_and_graph(self):
        for L in (3, 9, 27):
            a = Counter({0: 1})
            for m in range(1, 10):
                b = Counter()
                for k, mult in a.items():
                    for j in range(-(L//2), L//2+1):
                        b[(k+j) % L] += mult
                a = b
                self.assertEqual(set(a.values()), {L**(m-1)})
                self.assertEqual(F(L**3, 1)*(F(1, L)**4), F(1, L))
        for n in (4, 8, 12, 16, 24, 32):
            p = ((np.arange(n)-n//2+.5)*2*pi/n)**2
            pair = (p[:, None]+p).ravel()
            p2 = pair[:, None]+pair
            self.assertAlmostEqual(float(p2.min()), (2*pi/n)**2)
            self.assertLess(float(np.mean(1/p2)), .16)
            for d in (3, 8, 14, 248):
                self.assertEqual(2*d*p2.size, 2*d*n**4)

    def test_strip(self):
        theta = 1-log(4)/log(7)
        self.assertGreater(theta, 3**-4)
        self.assertLess((7+1/7)/16, 1)
        self.assertGreater((4+1/4)/16, 1/4)
        for ratio in (3, 9, 81):
            for M, eta in ((5, .4), (1, 10), (100, 1)):
                A = 1+max(2*M, (M*(1-theta)+eta)/(theta-ratio**-4))
                self.assertLess(M-theta*(M+A), -eta-A/ratio**4)
                self.assertLess((.125+.25+.5), 1)

    def test_zeros(self):
        # Positive real examples with conjugate roots approaching the interval,
        # and order proportional to V. The integral check is a regression only.
        t = (np.arange(24000)+.5)/(8*24000)
        a = 6
        c = log(1.5)
        exponent = c/(2*a)
        for V in (1, 10, 10000):
            z = .068+1j/(1+V**2)
            roots = [(z, V), (z.conjugate(), V)]
            self.assertLess(deficit(roots, V, -.125), a)
            val = deficit(roots, V, t)
            self.assertLess(np.mean(np.exp(exponent*val)), 12*exp(3*a*exponent))
            self.assertLessEqual(2*V*c, a*V)
            self.assertLessEqual(2*V*exponent/V, .5)
            # Blaschke identity in the displaced disk in the proof.
            y, r = -.125, .75
            on_circle = y+r*np.exp(2j*pi*t*8)
            b = r*(on_circle-z)/(r*r-(z-y).conjugate()*(on_circle-y))
            np.testing.assert_allclose(abs(b), 1, atol=1.e-14, rtol=0)


if __name__ == "__main__":
    unittest.main()
