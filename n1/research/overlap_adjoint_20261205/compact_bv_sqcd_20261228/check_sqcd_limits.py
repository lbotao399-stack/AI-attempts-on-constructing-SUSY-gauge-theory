"""Direct tests of cone, Gaussian and logarithmic coefficients in sqcd_limits.md."""
from math import log, pi
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.linalg import null_space, orth

a = run_path(str(Path(__file__).resolve().with_name("sqcd_limits.py")))
match = a["match"]
op = match["op"]


def close(x, y, tol=1.e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


class Cone(unittest.TestCase):
    def test_grid_orbits(self):
        for side in (2, 4, 6, 8, 10):
            for ap in (True, False):
                weights, b, f, k = a["grid"](side, ap)
                p = (2*np.indices([side]*4).reshape(4, -1).T+int(ap))*pi/side
                if not ap:
                    p = p[1:]
                for full, reduced in zip(match["symbols"](p), (b, f, k), strict=True):
                    close(np.sort(full), np.sort(np.repeat(reduced, weights)))

    def test_radial(self):
        for vertex in (False, True):
            det = a["Product"](2, vertex)
            for f in (1, 2, 3):
                expected = a["abelian_asymptotic"](det, f)
                r = a["abelian_exact"](det, f, 1.e-10)
                if f == 1:
                    close(expected, 4*pi**4/16**2)
                    r = (r-a["abelian_exact"](det, f, 1.e-7))/log(1.e3)
                close(r/expected, 1, 2.e-6)
            t0 = a["abelian_exact"](det, 1, 1.e-35)
            avg = a["abelian_exact"](det, 1, 1.e-35, 1)/t0
            var = a["abelian_exact"](det, 1, 1.e-35, 2)/t0-avg**2
            close(avg, .25, .015)
            close(var, 1/48, .005)

    def test_boson_hessian(self):
        # SU(3) with f=5. Construct the entire real bosonic Hessian from
        # covariant differences in orthonormal gauge and canonical scalar units.
        side, v, f = 2, 16, 5
        rng = np.random.default_rng(4704)
        t = np.array([np.kron(np.eye(f), m)
                      for m in op["realify"](op["su_generators"](3))])
        d, n, _ = t.shape
        z = (rng.normal(size=(f, 6)) *
             np.exp(1j*rng.uniform(0., 2*pi, size=(f, 1)))).ravel()/2
        close(np.einsum("i,aij,j->a", z.conj(), 1j*t, z), 0.)
        m = match["gram"](z, t)
        close(m.imag, 0)
        lam = np.linalg.eigvalsh(m.real)
        self.assertGreater(min(lam), .01)
        # The variation of the canonical real scalar in a gauge direction.
        tz = t@z
        j = np.sqrt(2)*np.column_stack([tz.real, tz.imag]).T
        normal = np.sqrt(2)*np.column_stack([-tz.imag, tz.real])
        close(j.T@j, m.real)
        close(normal@normal.T, m.real)
        close(normal@j, 0.)

        eye = np.eye(v)
        grad = np.vstack([np.roll(eye.reshape([side]*4+[v]), -1, axis=i).reshape(v, v)
                          - eye for i in range(4)])
        lap = grad.T@grad
        perp = null_space(grad.T)
        self.assertEqual(perp.shape, (4*v, 3*v+1))
        real_w = np.kron(null_space(np.ones((1, v))), np.eye(2*n))
        real_n = np.kron(np.ones((v, 1))/np.sqrt(v), orth(normal.T))
        scalars = np.column_stack([real_w, real_n])
        hop_b = np.kron(perp, j)
        hop_s = np.kron(grad, np.eye(2*n))@scalars
        mu_s = np.kron(eye, normal)@scalars
        kinetic = np.kron(perp.T@np.kron(np.eye(4), lap)@perp, np.eye(d))
        cross = hop_b.T@hop_s
        close(cross, 0)
        hess = np.block([[kinetic+hop_b.T@hop_b, cross],
                         [cross.T, hop_s.T@hop_s+mu_s.T@mu_s]])
        result = 2*np.log(np.diag(np.linalg.cholesky(hess))).sum()
        per = a["grid"](side, False)
        k = np.repeat(per[-1], per[0])
        expected = (5*np.log(lam).sum()+(3*d+2*n)*np.log(k).sum()
                    + 4*np.log1p(lam[:, None]/k).sum())
        close(result, expected, 1.e-12)


if __name__ == "__main__":
    unittest.main()
