"""Small spectral tests of simple_local_charges.md. No field theory simulation."""
from itertools import combinations, product
from math import cos, cosh, exp, log, pi, sqrt
import unittest

import numpy as np
from scipy.optimize import brentq


def factor(b, energy):
    """Entire cosine factor on the real axis, for moderate parameters."""
    w = b*b*(exp(b)*energy-1)
    return (cos(sqrt(w)) if w >= 0 else cosh(sqrt(-w)))/cosh(b)


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=3e-11, atol=5e-11)


class TestProfiles(unittest.TestCase):
    def test_sides(self):
        for b in (1, 2.5, 4, 9):
            gap = exp(-b)
            close(factor(b, 0), 1)
            for c in np.linspace(0, 1, 257):
                self.assertLessEqual(abs(factor(b, gap*c)), 1+1.e-14)
                self.assertLessEqual(abs(factor(b, gap*(1+10*c))), 2*exp(-b))
        # The same convolution factor is even and common on the two
        # sides. Exhibit why discarding the sign of energy is dangerous.
        for k in (3, 6, 9):
            b = brentq(lambda u: u*u*(exp(u)-1)-(2*pi*k)**2, 1, 10)
            self.assertLess(abs(factor(b, 1)), .2)
            self.assertGreater(abs(factor(b, -1)*factor(b, 1)), 1.e4)
        for b in (4., 6., 10.):
            self.assertLess(3*log(b)+1.5*b, 3*b)
        # A position after two omitted slots still has three factors.
        heights = np.arange(1., 9.)
        self.assertLess(np.max(np.abs([factor(4, E) for E in heights])), .04)

    def test_gap_masks(self):
        # The characteristic function at the energy of a residual
        # operator is a product over a contiguous run of gaps.
        n = 6
        times = np.array([.0, .75])
        weights = np.array([.4-.1j, .6+.1j])
        m = np.array(list(product(range(len(times)), repeat=n)))
        W = weights[m].prod(axis=1)
        t = np.cumsum(times[m], axis=1)
        characteristic = lambda E: weights@np.exp(1j*E*times)
        total = 0
        for r in range(n+1):
            for inds in combinations(range(n), r):
                energies = np.array([.5+3*abs(np.cos(i)) for i in inds])
                residual = np.column_stack([t[:, i] for i in inds]) if r else t[:, :0]
                differences = np.diff(residual, axis=1, prepend=np.zeros((len(t), 1)))
                value = W@np.exp(1j*(differences@energies))
                previous, expected = -1, 1
                for i, E in zip(inds, energies, strict=True):
                    expected *= characteristic(E)**(i-previous)
                    previous = i
                close(value, expected)
                total += 1
        print(total, "gap patterns")

    def test_local_commutators(self):
        # A two-level distant odd mode supercommutes with the local
        # 3-dimensional model (one vacuum, a positive-energy doublet).
        T = np.zeros((3, 3))
        T[1, 2] = 1
        parity = np.diag([1., 1., -1.])
        local = lambda a: np.kron(a, np.eye(2))
        omega = np.eye(6)[0]
        q = local(T)
        b = q.T
        def Z(t):
            return np.kron(parity, [[0, np.exp(-1j*t)], [np.exp(1j*t), 0]])
        ts = np.array([0, pi/2])
        weights = np.array([(1-1j)/2, (1+1j)/2])
        close(weights.sum(), 1.)
        close(weights@np.exp(1j*ts), 0.)
        # Exact zero on the outgoing positive frequency, and a large
        # value on the other. Use discrete measures here only.
        self.assertGreater(abs(weights@np.exp(-1j*ts)), 1.)
        rng = np.random.default_rng(29)
        fields = []
        for sign in (-1, 1, 1, -1):
            a = rng.normal(size=(3, 3))
            A = local(a + sign*parity@a@parity)
            for t in ts:
                close(Z(t)@A-sign*A@Z(t), 0)
            fields.append(A)
        A, B, C, D = fields
        expected = A@q@B@b@C@q@D@omega
        self.assertGreater(np.linalg.norm(expected), .001)
        observed = np.zeros(6, complex)
        for i, j, k in product(range(2), repeat=3):
            t1, t2, t3 = np.cumsum(ts[[i, j, k]])
            term = A@(q+Z(t1))@B@(b+Z(t2))@C@(q+Z(t3))@D@omega
            observed += weights[i]*weights[j]*weights[k]*term
        close(observed, expected)
        # Mixed bracket, including an odd local input.
        state = A@omega
        summed = np.zeros(6, complex)
        for i, j in product(range(2), repeat=2):
            first, second = Z(ts[i]), Z(ts[i]+ts[j])
            bracket = (q+first)@(b+second)+(b+first)@(q+second)
            summed += weights[i]*weights[j]*bracket@state
        close(summed, local(np.diag([0, 1, 1]))@state)
        self.assertGreater(np.linalg.norm(summed), .1)


if __name__ == "__main__":
    unittest.main()
