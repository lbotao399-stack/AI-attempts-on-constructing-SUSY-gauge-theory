"""Tests of the all-flavor limit on full spin-cut matrices and saturated sources.

Use python3 -I -B -W error check_higgs.py. These are finite background tests.
"""
from pathlib import Path
import os
import runpy
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np

modules = Path(__file__).resolve().parent
op = runpy.run_path(str(modules / "overlap.py"))
sampler = runpy.run_path(str(modules / "mesons.py"))["ScalarLaw"]
pf, spf, overlap = (op[k] for k in ("log_pfaffian", "source_pfaffian", "overlap"))
sqcd, spin, charge = (op[k] for k in ("sqcd_matrix", "spin_lift", "C"))
vol, shape = 16, (2, 2, 2, 2)


def close(u, v, tol=1.e-10):
    np.testing.assert_allclose(u, v, rtol=tol, atol=tol)


def flat(r):
    return overlap(np.tile(np.eye(r), (vol, 4, 1, 1)), shape)[0]


def paired(q, anti):
    z = np.stack([q+anti.T, (q-anti.T)/1j], axis=1)
    return z.transpose(2, 1, 0).reshape(-1)/np.sqrt(2)


def ratio(read, logdenom):
    phase, mag = read
    return phase*np.exp(mag-logdenom)


def pairing(d, r):
    return spin(charge, vol, r) @ d


class Higgs(unittest.TestCase):
    def test_real_and_complex_orbit_ranks(self):
        for n in range(2, 6):
            ts = op["realify"](op["su_generators"](n))
            for f in range(1, n+2):
                law = sampler(n, f, vol, seed=2026)
                z = paired(*law.draw())
                gens = np.array([np.kron(np.eye(f), t) for t in ts])
                tangent = (gens @ z).T
                close(op["moment"](z[None], gens), 0)
                k = 2*n*f-law.shape
                self.assertEqual(np.linalg.matrix_rank(tangent), k)
                real_t = np.vstack([tangent.real, tangent.imag])
                self.assertEqual(np.linalg.matrix_rank(real_t), k)
                close((tangent.conj().T @ tangent).imag, 0)
                # Direct moment derivative in the iT directions.
                p = (z[:, None] + 1j*tangent).T
                m = (z[:, None] - 1j*tangent).T
                diff = (op["moment"](p, gens)-op["moment"](m, gens))/2
                close(diff, 2*real_t.T @ real_t)
                if f >= 2:
                    singular = z.copy()
                    singular[2*n:] = 0
                    # Return to a real, D-flat vector on the smaller stratum.
                    lower = (gens @ singular.real).T
                    self.assertEqual(np.linalg.matrix_rank(lower), 2*n-1)

    def test_complex_normal_saturation(self):
        # Two independent pairs with genuinely non-real tangent space.
        n, f, k, r, m = 2, 2, 3, 8, 5
        g = np.array([np.kron(np.eye(f), t) for t in op["realify"](op["su_generators"](n))])
        z = 4*paired(*sampler(n, f, vol, seed=305).draw())
        tangent = (g @ z).T
        frame = np.linalg.qr(tangent, mode="complete")[0]
        normal = frame[:, k:]
        self.assertGreater(np.linalg.norm((normal @ normal.conj().T).imag), 0.2)
        close(op["moment"](z[None], g), 0.)
        u = np.kron(np.eye(vol), np.kron(np.diag([1, 1, 0, 0]), normal)
                    + np.kron(np.diag([0, 0, 1, 1]), normal.conj()))
        dg, dw = flat(k), flat(r)
        a, b = len(dg), len(dw)
        phi = np.tile(z, (vol, 1))
        y = 0.74-0.31j
        d0 = flat(1)
        ph0, l0 = pf(pairing(d0, 1))
        ph1, l1 = pf(pairing(np.eye(len(d0))-d0, 1))
        close([ph0, ph1], 1.)
        det = np.linalg.slogdet(tangent.conj().T @ tangent)[1]/2
        crossing = 4*vol*(k*np.log(abs(y))+det)
        spectator = m*l0 + 2*k*l1
        p = np.zeros((2*(a+b), a+b+4*vol*m), complex)
        p[:a, :a] = np.eye(a)
        p[2*a:2*a+b, a:a+b] = np.eye(b)
        p[2*a+b:, a+b:] = u
        free = sqcd(dg, dw, phi, g, 0, summed=True)
        # Formula (11), with all original matter coordinates retained.
        projected = p.T @ free @ p
        close(pf(projected), (1, spectator))
        rng = np.random.default_rng(257)
        rows = rng.standard_normal((2, len(free)))/np.sqrt(len(free))
        # Remove the L_lambda block, whose insertions have an explicit s^-1.
        rows[:, a:2*a] = 0
        expected = ratio(spf(projected, rows @ p), spectator)
        self.assertGreater(abs(expected), 1.e-4)
        # Independent full limiting crossing block, without the projection.
        full = sqcd(dg, dw, phi, g, y, summed=True)
        full[:2*a, a:2*a] = 0
        full[a:2*a, :2*a] = 0
        close(ratio(pf(full), crossing+spectator), 1, 3.e-9)
        close(ratio(spf(full, rows), crossing+spectator), expected, 3.e-9)
        # A nonconstant normal offset and finite radius check.
        directions = rng.normal(size=(vol, m)) + 1j*rng.normal(size=(vol, m))
        s = 2.e7
        offset = 0.12*(directions @ normal.T)
        mat = sqcd(dg, dw, s*phi+offset, g, y, summed=True)
        mat[a:2*a, :] /= s
        mat[:, a:2*a] /= s
        close(ratio(pf(mat), crossing+spectator), 1., 2.e-5)
        close(ratio(spf(mat, rows), crossing+spectator), expected, 2.e-5)

    def test_unbroken_rotations_and_singular_dual(self):
        # SO(3) with a defining real chiral. H=SO(2) fixes the last coordinate.
        g = np.array([np.roll(np.roll(np.array([[0., -1., 0.], [1., 0., 0.],
                                                [0., 0., 0.]]), i, axis=0), i, axis=1)
                      for i in range(3)])/2
        # Algebra basis is in the order z, x, y. Reorder to match vector components.
        g = g[[1, 2, 0]]
        u = np.tile(np.eye(3), (vol, 4, 1, 1))
        for mu, theta in enumerate([0.4, -0.37, 0.2, 0.7]):
            u[:, mu, :2, :2] = [[np.cos(theta), -np.sin(theta)],
                                 [np.sin(theta), np.cos(theta)]]
        close(op["adjoint"](u, g), u)
        d = overlap(u, shape)[0]
        d2, d1 = overlap(u[:, :, :2, :2], shape)[0], flat(1)
        pf0 = pf(pairing(d1, 1))
        pf1 = pf(pairing(np.eye(len(d2))-d2, 2))
        close([pf0[0], pf1[0]], 1)
        phi = np.tile([[0., 0., 0.6+0.8j]], (vol, 1))
        y = 0.3j
        mat = sqcd(d, d, phi, g, y, summed=True)
        mask = np.zeros(len(mat), bool)
        mask[len(d):2*len(d)] = np.tile([True, True, False], 4*vol)
        mat[mask, :2*len(d)] = 0
        mat[:2*len(d), mask] = 0
        expected = 2*(pf0[1]+pf1[1])+8*vol*np.log(abs(y)/2)
        close(ratio(pf(mat), expected), 1., 2.e-9)
        # Commuting holonomies can undo the spin cuts on one weight. The Wilson
        # gap does not then imply invertibility of the matter or dual overlap.
        u[:, :, :2, :2] = [[0., -1.], [1., 0.]]
        d2, gap = overlap(u[:, :, :2, :2], shape)
        self.assertGreater(gap, .99)
        for dr in (d2, np.eye(len(d2))-d2):
            self.assertLess(np.min(np.linalg.svd(dr, compute_uv=False)), 1.e-12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
