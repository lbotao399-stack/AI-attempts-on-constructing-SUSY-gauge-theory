"""Boundary particle numbers and interacting point-field norms in heat_scalars.md."""
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

slab = run_path(str(Path(__file__).with_name("check_heat_positive.py")))


def point_moments(n, u, t, m, y):
    """Time-only model in heat_positive.md, with one chiral scalar and cubic vertex."""
    _, g, _, B = slab["blocks"](n, u, t, np.eye(1))
    g = np.linalg.solve(np.eye(2*n)+g*np.tile([m, m.conjugate()], n), g)
    moment = slab["moments"](B)
    parts = []
    for k in range(n+1):
        for I, J in product(combinations(range(n), k), repeat=2):
            ix = [2*i for i in I]+[2*j+1 for j in J]
            parts.append((I, J, abs(y)**(2*k)*np.linalg.det(g[np.ix_(ix, ix)])))

    def raw(P, Q):
        return sum(c*moment(I+P, J+Q) for I, J, c in parts)
    Z = raw((), ())

    def corr(a=0, b=0, k=0):
        # r0^a r1^b and kth falling factorial of the cut number.
        base = (0,)*a+(1,)*b
        return sum(comb(k, j)*raw(base+(0,)*j+(1,)*(k-j),
                                   base+(1,)*j+(0,)*(k-j)) for j in range(k+1))/Z
    return corr


def coherent(x, k=48):
    v = np.ones(k)
    v[1:] = np.cumprod(np.sqrt(2)*x/np.sqrt(np.arange(1, k)))
    return np.exp(-x*x)*v


class Scalars(TestCase):
    def test_gram(self):
        for n in (2, 4):
            corr = point_moments(n, 0.135, 0.43, -0.11-0.42j, 0.87)
            G = np.array([[corr(i, j) for j in range(4)] for i in range(4)])
            np.testing.assert_allclose(G.conj().T, G, rtol=1e-11, atol=1e-11)
            eigen = np.linalg.eigvalsh(G)
            self.assertGreater(np.min(eigen), 1e-6)
            numbers = np.array([corr(k=j) for j in range(7)])
            self.assertGreater(numbers.real.min(), 0)
            self.assertLess(np.abs(numbers.imag).max(), 1e-9)
            print(n, "radial Gram eigenvalues", eigen, "number moments", numbers[:4].real)
            # Cauchy bound on the adjoint of (a_1^2 + a_2^2)^k / 2^k.
            for k in range(1, 4):
                z = np.array([corr(i+k, 0) for i in range(4)])
                norm = np.vdot(z, np.linalg.solve(G, z))
                upper = factorial(2*k)*sum(comb(2*k, j)*numbers[j]/factorial(j)
                                           for j in range(2*k+1))
                self.assertLessEqual(norm.real, upper.real+1.e-9)

    def test_readout(self):
        a = np.diag(np.sqrt(np.arange(1, 48)), 1)
        I = np.eye(48)
        for v, w in product((-0.3, 0.25, 1, 1.2), repeat=2):
            x, y = coherent(v), coherent(w)
            np.testing.assert_allclose(a@x/np.sqrt(2), v*x, atol=1e-16)
            z = np.exp(-(v-w)**2)
            N = a.T@a
            P = I
            for j in range(6):
                self.assertAlmostEqual(float(x@P@y), (2*v*w)**j*z, delta=5e-12)
                P = P@(N-j*I)


if __name__ == "__main__":
    main()
