"""Reflection of the full spin matrix and orbit pinning in higgs_selection.md."""
import os
from math import pi, sqrt, exp
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.linalg import block_diag
from scipy.special import roots_genlaguerre, roots_hermite

here = Path(__file__).resolve().parent
a = run_path(str(here/"sqcd_matching.py"))
op = a["op"]
dense = run_path(str(here/"check_overlap.py"))


def close(x, y, tol=1.e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def rising(u, n):
    return prod(u+j for j in range(n))


def scaled_tilt(h, t, order):
    """Compute h**3 times the U(1), f=2 tilt of the limiting radial law.

    Logically this checks the large-h limit of the continuum tilt, not a
    simultaneous limit of the lattice regulator. For the stated h and t
    both Gaussian nodes and angular nodes lie inside the exact domain.
    """
    z, w = roots_hermite(order)
    u, v = roots_genlaguerre(order, 1.5)
    x = (t+z/sqrt(h))[:, None]
    r = 2*h*t*x
    y = u[None, :]/r
    if np.any((y <= 0) | (y >= 1)):
        raise ValueError("h too small for this bulk quadrature")
    angular = (8/pi)*(np.arcsin(np.sqrt(y))-np.sqrt(y*(1-y)))
    radial = 3*x**2*np.exp(-x**3/(16*pi**2))/(16*pi**2)
    return h**2.5*np.sum(radial*w[:, None]*angular*v[None, :]/(r*u[None, :]**1.5))


class Pinning(unittest.TestCase):
    def test_reflection(self):
        # Nonflat SU(2) links, complex site-dependent matter off the cone.
        shape = (2,)*4
        v = prod(shape)
        t = op["su_generators"](2)
        u = dense["random_su"](2, 867, 1.e-4, (v, 4))
        links = op["adjoint"](u, t)
        matter = op["realify"](u)
        rng = np.random.default_rng(3465)
        z = rng.normal(size=(v, 4))+1j*rng.normal(size=(v, 4))
        rev = np.arange(v).reshape(shape)[:, :, :, ::-1].ravel()
        pre = np.roll(np.arange(v).reshape(shape), 1, axis=3).ravel()
        permutation = np.eye(v)[rev]
        s = 1j*op["C"]@op["GAMMA"][3]
        close(np.linalg.det(s), 1.)
        blocks = [np.kron(permutation, np.kron(s, np.eye(k))) for k in (3, 3, 4, 4)]
        r = block_diag(*blocks)

        def reflect(ll):
            other = ll[rev].copy()
            other[:, 3] = ll[pre[rev], 3].conj().transpose(0, 2, 1)
            return other

        def build(lg, lw, zz):
            g = op["overlap"](lg, shape)[0]
            q = op["overlap"](lw, shape)[0]
            return a["filtered_matrix"](g, q, zz, op["realify"](t), .22, lg, shape, .03471)
        orig = build(links, matter, z)
        image = build(reflect(links), reflect(matter), z[rev])
        close(r.T@orig.conj()@r, image)
        close(op["kinetic"](matter, shape, z), op["kinetic"](reflect(matter), shape, z[rev]))

    def test_angular_beta(self):
        for f in range(2, 10):
            q = Fraction(2*f-1, 2)
            for j in range(16):
                actual = sum(Fraction(comb(j, k)**2*factorial(k)*factorial(j-k),
                                      rising(f, k)*rising(f, j-k)*4**j)
                             for k in range(j+1))
                expected = factorial(j)*rising(q, j)/(rising(f, j)*rising(2*f-1, j))
                self.assertEqual(actual, expected)

    def test_laplace(self):
        for t in (1., 2.5, 4.):
            expected = (3*exp(-t**3/(16*pi**2))/(16*sqrt(2)*pi**2*t**3))
            r = [scaled_tilt(h, t, 28)/expected for h in (200., 2000., 20000.)]
            self.assertLess(abs(r[2]-1), .0001)
            self.assertLess(abs(r[2]-1), abs(r[1]-1))
            self.assertLess(abs(r[1]-1), abs(r[0]-1))
            close(scaled_tilt(2000., t, 14), scaled_tilt(2000., t, 28), 1.e-11)


if __name__ == "__main__":
    unittest.main()
