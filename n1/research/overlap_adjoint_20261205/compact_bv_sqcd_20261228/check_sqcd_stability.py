"""Checks of resonant holonomy signs and determinants used in sqcd_tubes.md."""
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np
from scipy.linalg import expm

here = Path(__file__).resolve().parent
a = run_path(str(here/"sqcd_matching.py"))
op = a["op"]
dense = run_path(str(here/"check_overlap.py"))
t = op["su_generators"](2)
pairs = t[:, None] @ t[None, :]
ad = 2*np.einsum("cij,abij->acb", t.conj(), pairs-pairs.swapaxes(0, 1)).real
n = 2
shape, v = (n,)*4, n**4
alpha = .03470809424462
close = dense["close"]


def spectral(shift, mass_sq, filt):
    """Log contribution from a pair of admixed gluino and matter colors."""
    meshes = np.meshgrid(*[np.pi*(np.arange(n)*2+1+shift)/n]*4, indexing="ij")
    momentum = np.stack(meshes, axis=-1).reshape(-1, 4)
    k = (1-np.cos(momentum)).sum(axis=1)
    omega = np.sqrt((k-1)**2+(np.sin(momentum)**2).sum(axis=1))
    d = (1+(k-1)/omega)/2
    return 2*np.log(d+mass_sq/4*(1-d)*(1+filt*(2*k)**2)**2).sum()


class Stability(unittest.TestCase):
    def test_holonomy_zero(self):
        self.assertEqual(ad[0, 1, 2], -1)
        links = np.broadcast_to(np.eye(3), (v, 4, 3, 3)).copy()
        for x, site in enumerate(np.ndindex(shape)):
            for mu in range(4):
                if site[mu] == n-1:
                    links[x, mu] = np.diag([-1., -1., 1.])
        d, _ = op["overlap"](links, shape)
        self.assertEqual(len(d)-np.linalg.matrix_rank(d, tol=1.e-10), 8)
        for filt in (0., alpha):
            for z in (.13, .2+1.3j):
                phi = np.tile([0, 0, z], (v, 1))
                close(op["kinetic"](links, shape, phi), 0.)
                close(op["moment"](phi, ad), 0.)
                close(a["gram"](phi[0], ad), 2*abs(z)**2*np.diag([1., 1., 0.]))
                matrix = a["filtered_matrix"](d, d, phi, ad, 1/np.sqrt(2), links, shape, filt)
                phase, size = op["log_pfaffian"](matrix)
                close(phase, 1.)
                close(size, 2*spectral(-1, 2*abs(z)**2, filt)+spectral(0, 0, filt))

    def test_conjugate(self):
        rng = np.random.default_rng(159)
        links = dense["random_su"](2, 56337, 1.e-5, (v, 4))
        u = op["adjoint"](links, t)
        adj = op["overlap"](u, shape)[0]
        matter = op["overlap"](op["realify"](links), shape)[0]
        s = op["realify"](t)
        phi = rng.normal(size=(v, 4))+1j*rng.normal(size=(v, 4))
        def matrix(z):
            return a["filtered_matrix"](adj, matter, z, s, 1/np.sqrt(2), u, shape, alpha)
        x, y = matrix(phi), matrix(-phi.conj())
        j = -op["C"]@op["CHI"]
        spin = np.zeros_like(x, dtype=float)
        pos = 0
        for m in (3, 3, 4, 4):
            q = op["spin_lift"](j, v, m)
            spin[pos:pos+len(q), pos:pos+len(q)] = q
            pos += len(q)
        close(spin @ y @ spin.T, x.conj())
        p, q = op["log_pfaffian"](x), op["log_pfaffian"](y)
        close(p[0], q[0].conjugate())
        close(p[1], q[1])
        close(a["counterterm"](phi, s, 1., .12, .03), a["counterterm"](-phi.conj(), s, 1., .12, .03))

    def test_fixed_space_tube(self):
        # SU(2) adjoint, fixed h=diag(-1,-1,1). The two broken generators
        # rotate a common axis in four real gauge and two real matter copies.
        rng = np.random.default_rng(356)
        for scale in (0., 1.e-4, .42):
            for g in (1.e-6, 1.e-4, 1.e-2):
                y = np.zeros((6, 3))
                y[:, 2] = scale*rng.normal(size=6)
                act = lambda v: np.stack([(v @ x.T).ravel() for x in ad[:2]], axis=1)
                L = act(y)
                close(L.T @ L, np.linalg.norm(y)**2*np.eye(2))
                vals = np.linalg.svd(L, compute_uv=False)
                rho = g/np.sqrt(g+vals**2)
                weight = np.linalg.det(np.eye(2)+L.T @ L/g)
                close(np.prod(rho)**4*weight/g**6, 1/np.prod(g+vals**2))
                delta = np.zeros_like(y)
                delta[:, :2] = rng.uniform(-.5, .5, size=(6, 2))
                delta[:4, :2] *= rho
                delta[4:, :2] *= g
                self.assertLess(np.linalg.norm(L.T @ delta.ravel()), 10*g)
                if scale == .42:
                    T = rng.uniform(-.01, .01, 2)
                    coord = lambda q: (L.T @ ((y+delta) @ expm(q[0]*ad[0]+q[1]*ad[1]).T).ravel())/vals**2
                    h = 1.e-6
                    jac = np.stack([(coord(T+h*e)-coord(T-h*e))/(2*h) for e in np.eye(2)], axis=1)
                    self.assertLess(np.linalg.norm(jac-np.eye(2)), .1)


if __name__ == "__main__":
    unittest.main()
