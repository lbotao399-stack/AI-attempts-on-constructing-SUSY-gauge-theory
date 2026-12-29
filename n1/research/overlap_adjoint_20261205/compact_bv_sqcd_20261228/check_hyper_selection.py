"""Tie between branches, harmonic lattice normalization, and spectral selection."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

model = run_path(str(Path(__file__).with_name("hyper_model.py")))


def symbols(n, shift):
    p = [2*np.pi*(j+shift)/n for j in np.ogrid[tuple(slice(n) for _ in range(4))]]
    k = sum(4*np.sin(x/2)**2 for x in p)
    w = k/2-1
    d = (1+w/np.sqrt(w*w+sum(np.sin(x)**2 for x in p)))/2
    return k, d


class Selection(TestCase):
    def test_tie(self):
        charges = np.array([[1, 0], [0, 1], [-1, -1]])
        rho = np.array([1j*np.diag(row) for row in charges.T])
        h = model["FullHyper"].unitary(np.zeros((2, 2, 2)), rho)
        for r, phi in [(2, h.from_pair(np.array([1., 2j]), np.zeros(3), np.zeros(3))),
                       (0, h.from_pair(np.zeros(2), np.ones(3), np.zeros(3)))]:
            np.testing.assert_allclose(h.constraints(phi), 0., atol=1.e-12)
            k = np.linalg.matrix_rank(h.orbit(phi), tol=1.e-10)
            l = np.linalg.matrix_rank(h.jacobian(phi), tol=1.e-10)
            self.assertEqual(2-k, r)
            self.assertEqual(2*h.n-k-l, 4)

    def test_grid(self):
        for n in (2, 4, 8, 16, 32):
            k0 = symbols(n, 0)[0].ravel()[1:]
            ks, d = symbols(n, .5)
            log_r = np.log(4*d/(1-d))
            self.assertGreaterEqual((log_r-np.log(ks)).min(), -1.e-14)
            self.assertGreater((log_r-np.log(ks)).mean(), 1.)
            comp = np.log(k0).sum()-np.log(ks).sum()-2*np.log(n)
            self.assertLess(abs(comp), 6.)

    def test_normalizations(self):
        # Independent logs for Hyper mass and the exact-sheet integral.
        # Vary the subgroup volumes and component counts even at equal rank.
        n, g = 8, .003
        V = n**4
        ks, p = symbols(n, .5)
        log0 = np.log(p).sum()
        logc = np.log1p(-p).sum()
        logD = np.log(symbols(n, 0)[0].ravel()[1:]).sum()
        l2pi = np.log(2*np.pi)
        d, nc, m = 14, 36, 12
        common = []
        for h, u, finite in [(0, 1, 3), (1, 2, 4), (2, 17, 5), (4, 11, 1)]:
            a, b, k = h+m//2, d+nc-h-m//2, d-h
            l = 2*nc-k-m
            K = ((3*k*V-m)*l2pi/2+3*k*V*np.log(g)-(3*k+l)*V*np.log(2)
                 +3*V*np.log(u*finite)+a*log0)
            J = (b*logc+((V-1)-4*V)*np.log(finite)
                 +3*h*(V-1)*(l2pi/2+np.log(g))
                 -3*(V-1)*np.log(u)+2*h*np.log(n)-h*logD)
            logR = (2*np.log(n)-3*(l2pi/2+np.log(g))-logD+V*np.log(4)
                    +log0-logc)
            common.append(K+J-h*logR-3*np.log(u)+np.log(finite))
        self.assertLess(np.ptp(common), 1.e-8)


if __name__ == "__main__":
    main()
