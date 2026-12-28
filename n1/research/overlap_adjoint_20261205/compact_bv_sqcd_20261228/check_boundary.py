"""Boundary phases: directly test the seam Gaussian and the two resonances."""
from itertools import product
from pathlib import Path
from runpy import run_path
import os
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np

base = Path(__file__).resolve().parent
op = run_path(str(base / "overlap.py"))
real = op["realify"]
paired = run_path(str(base / "check_higgs.py"))["paired"]
shape = (2, 2, 2, 2)
v = int(np.prod(shape))


def incidence(periods):
    volume = int(np.prod(periods))
    mat = np.zeros((4*volume, volume))
    seam = np.zeros(4*volume)
    flat = np.zeros_like(seam)
    for x, loc in enumerate(np.ndindex(*periods)):
        for mu in range(4):
            y = list(loc)
            y[mu] = (y[mu]+1) % periods[mu]
            target = np.ravel_multi_index(tuple(y), periods)
            mat[4*x+mu, x], mat[4*x+mu, target] = -1, 1
            if mu == 0:
                flat[4*x] = 1/periods[0]
                seam[4*x] = float(y[0] == 0)
    return mat, seam, flat


def close(a, b, tol=1.e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


class Boundary(unittest.TestCase):
    def test_seam_projection(self):
        for periods in (shape, (4, 2, 2, 6), (6, 2, 4, 2)):
            mat, seam, flat = incidence(periods)
            length = periods[0]
            r = np.array([loc[0] for loc in np.ndindex(*periods)])/length
            close(seam+mat@r, flat)
            close(flat@flat, len(r)/length**2)
            close(mat.T @ flat, 0)
            pinned = mat[:, 1:]
            minimizer = np.linalg.solve(pinned.T @ pinned, -pinned.T @ seam)
            close(minimizer, r[1:])
            close(seam+pinned@minimizer, flat)
            # Untwisted complex scalar determinant det'(Delta) = V * tau_Lambda.
            logtree = np.linalg.slogdet(pinned.T @ pinned)[1]
            evals = np.linalg.eigvalsh(mat.T @ mat)
            close(np.log(evals[1:]).sum(), np.log(len(r))+logtree)
            phi = 0.12
            twisted = mat.astype(complex)
            twisted[(mat == 1) & (seam == 1)[:, None]] *= np.exp(1j*phi)
            close(np.linalg.eigvalsh(twisted.conj().T @ twisted)[0],
                  4*np.sin(phi/(2*length))**2)

    def test_resonant_full_columns(self):
        # A meson support at theta=pi and a baryon support at theta=2pi/3.
        # Holonomies are flat but the quarks see the nontrivial phase.
        for n, q, anti, phase, h in [
            (2, np.array([[1.], [0.]]), np.array([[1., 0.]]), np.pi, -np.eye(2)),
            (3, np.eye(3), np.zeros((3, 3)), 2*np.pi/3,
             np.exp(-2j*np.pi/3)*np.eye(3)),
        ]:
            f = q.shape[1]
            t = op["su_generators"](n)
            gens = np.array([np.kron(np.eye(f), real(a)) for a in t])
            z = paired(q, anti)
            g = np.kron(np.eye(f), real(h))
            close(np.linalg.det(h), 1)
            close(op["moment"](z[None], gens), 0)
            close(np.exp(1j*phase)*g@z, z)
            u = np.tile(np.eye(2*n*f), (v, 4, 1, 1))
            for i, loc in enumerate(np.ndindex(*shape)):
                if loc[0] == shape[0]-1:
                    u[i, 0] = g
            # Use a single flavor to check the two free inverse conditions.
            d, gap = op["overlap"](u[:, :, :2*n, :2*n], shape)
            self.assertGreater(gap, 0.99)
            for block in (d, np.eye(len(d))-d):
                self.assertGreater(np.linalg.svd(block, compute_uv=False)[-1], 0.08)
            if n == 3:
                # The normal plus and minus columns differ. Check their pairing.
                tangents = (gens @ z).T
                k = np.linalg.matrix_rank(tangents)
                normal = np.linalg.qr(tangents, mode="complete")[0][:, k:]
                dw = d.reshape(v, 4, 2*n, v, 4, 2*n)
                # Embed the one-flavor block into all flavors, preserving site-spin order.
                dw = np.einsum("xiajkb,uv->xiuajkvb", dw, np.eye(f)).reshape(
                    len(d)*f, len(d)*f)
                lift = np.kron(np.eye(v), np.kron(np.diag([1, 1, 0, 0]), normal)
                               + np.kron(np.diag([0, 0, 1, 1]), normal.conj()))
                c = op["spin_lift"](op["C"], v, 2*n*f)
                effective = lift.T @ c @ np.linalg.solve(np.eye(len(dw))-dw, dw @ lift)
                close(effective+effective.T, 0)
                self.assertGreater(np.linalg.svd(effective, compute_uv=False)[-1], .1)

    def test_torus_relation(self):
        # U(1) weights +2 and -3 can close the phase through a degree-five invariant.
        # Check the quantitative telescoping estimate near the identity.
        p = np.array([3/5, 2/5])
        w = np.array([2, -3])
        close(w@p, 0)
        for phase, angle in product(np.linspace(-np.pi/5, np.pi/5, 21),
                                    np.linspace(-np.pi, np.pi, 91)):
            discrepancy = np.linalg.norm((np.exp(1j*(phase+w*angle))-1)*np.sqrt(p))
            self.assertGreaterEqual(discrepancy+1.e-14, 2*np.sqrt(p.min())*abs(phase)/np.pi)
        close(np.exp(1j*(2*np.pi/5 + w*(4*np.pi/5))), 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
