"""Threshold derivative, singular strata and the small-mass row factors."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

root = Path(__file__).parent
u = run_path(str(root/"unit_mass.py"))
orbit = run_path(str(root/"check_principal_bv.py"))
rng = np.random.default_rng(101197)


def rand(a, b):
    return rng.normal(size=(a, b))+1j*rng.normal(size=(a, b))


def unit(a):
    x = rand(a, a)
    return expm(x-x.conj().T)


def close(x, t, tol=3.e-10):
    np.testing.assert_allclose(x, t, atol=tol, rtol=tol)


class UnitVertex(TestCase):
    def test_chiral_congruence(self):
        for m, n in [(4, 7), (8, 3), (7, 7), (0, 2)]:
            P, Q = unit(m), unit(n)
            y = rand(m, n)
            for b in [1., 2.1, 12.]:
                h, j = u["normalized"](y, b)
                h1, j1 = u["normalized"](P.conj()@y@Q.conj().T, b)
                close(h1, P.conj()@h@Q.conj().T)
                close(j1, j)
                h2, j2 = u["normalized"](y.T, b)
                close(h2, h.T)
                close(j2, j)
                if b == 12.:
                    self.assertTrue(np.array_equal(h, y))
                    self.assertEqual(j, 0.)

    def test_derivative(self):
        for b in [1., 3.5]:
            y = unit(8)@np.diag(b*np.array([0., .2, 1., 1.38, 1.38, 2., 2., 3.]))@unit(8)
            y = np.vstack((y, np.zeros((1, 8))))
            for z in [rand(9, 8), 1j*y]:
                dy, dl = u["direction"](y, z, b)
                h = 1.e-5
                x, j = u["normalized"](y+h*z, b)
                x0, j0 = u["normalized"](y-h*z, b)
                close(dy, (x-x0)/(2*h), 2.e-7)
                close(dl, (j-j0)/(2*h), 2.e-7)
            h0, _ = u["normalized"](y, b)
            close(dy, 1j*h0)
            close(dl, 0.)

    def test_absolute_bound(self):
        for n in range(1, 40):
            m = n//2+1
            y = rand(m, n)*10.**rng.uniform(-3, 2, size=(m, 1))
            if n%2 == 0:
                y[0] = 1.e-14*y[-1]
            h, j = u["normalized"](y, 1.3)
            s = np.linalg.svd(y, compute_uv=False)
            hc = np.linalg.svd(h, compute_uv=False)
            cost = np.log1p(hc).sum()+j/4
            self.assertLessEqual(cost, np.log1p(2*s).sum()+1.e-8)
            bound = m*np.log(2)/2+np.log1p((abs(y)**2).sum(axis=1)).sum()/2
            self.assertLessEqual(np.log1p(s).sum(), bound+1.e-8)

    def test_principal_limit(self):
        q, E, U, D = orbit["frames"](orbit["p"])
        t = orbit["t"]
        y = .51
        target = -1j*np.vstack((E.conj().T, np.zeros((3, 10))))
        err = 100.
        for s in [512., 2048., 8192.]:
            v = U@orbit["to_complex"](orbit["y"])
            phi = s*q+v+1j*E@orbit["b1"]/s
            H, logj = u["local"](phi[None, :], t, y, np.sqrt(s))
            loss = (np.linalg.norm(H[0]-target)
                    + abs(logj[0]-4*np.log(D)-28*np.log(s*y)))
            self.assertLess(loss, err/3.)
            self.assertLess(loss*s, 20.)
            close((H[0]@H[0].conj().T)[:7, :7], np.eye(7), 2.e-8)
            err = loss

    def test_nonlinear_unit_pair(self):
        # At a heavy real orbit the local matrix tends to a unitary pairing.
        y = np.array([[0., 1j, 0.], [-1j, 0., 0.], [0., 0., 0.]])
        for b in [1., 7., 131.]:
            s = 2.5*b
            z, j = u["normalized"](y*s, b)
            close(z, y)
            close(j, 8*np.log(s))


if __name__ == "__main__":
    main()
