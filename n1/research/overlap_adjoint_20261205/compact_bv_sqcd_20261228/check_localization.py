"""Finite checks for matrix, localization, holonomy and free_matter.

The analytic bounds and existence of a trajectory are separate from these
computations. No group or continuum integral is estimated by sampling links.
"""
from itertools import combinations, combinations_with_replacement, product
import math
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
import sympy as sp

here = Path(__file__).resolve().parent
op = run_path(str(here / "overlap.py"))
maxwell = run_path(str(here / "check_maxwell.py"))
ga, chir, c = maxwell["ga"], maxwell["chir"], maxwell["c"]
I = sp.eye(4)
planes = list(combinations(range(4), 2))
close = maxwell["close"]


def exponential(a):
    vals, u = np.linalg.eigh(1j*a)
    return (u*np.exp(-1j*vals)[..., None, :]) @ u.conj().swapaxes(-1, -2)


def compact_curvature(a, basis):
    shape = (2,)*4 + a.shape[1:]
    link = exponential(a)
    off = [np.roll(link.reshape(shape), -1, axis=i).reshape(link.shape) for i in range(4)]
    loops = np.stack([link[:, i] @ off[i][:, j]
                      @ off[j][:, i].conj().transpose(0, 2, 1)
                      @ link[:, j].conj().transpose(0, 2, 1) for i, j in planes], axis=1)
    field = 2*np.einsum("aij,xpij->xpa", basis.conj(), loops).real
    # 2 Re tr(1-U) = ||1-U||_HS^2 avoids cancellation.
    action = np.linalg.norm(np.eye(link.shape[-1]) - loops)**2
    return field, action


def grid(n, theta):
    axes = np.meshgrid(*([np.arange(n)]*4), indexing="ij")
    p = (2*np.pi*np.stack(axes, axis=-1).reshape(-1, 4) + theta)/n
    sin2 = np.sum(np.sin(p)**2, axis=1)
    b = 2*np.sum(np.sin(p/2)**2, axis=1)-1
    w = np.sqrt(b*b+sin2)
    s = (1+b/w)/2
    mask = b < 0
    s[mask] = sin2[mask]/(2*w[mask]*(w[mask]-b[mask]))
    return s, 2*(1+b)+n**-2


def log_sum(x):
    return np.sum(np.log(x), dtype=np.longdouble)


class Localization(unittest.TestCase):
    def test_logarithm_independent_singular_values(self):
        # Ordered eigenvalues x>=y>=z of a real 3 by 4 rectangular Gram.
        # Density proportional to Vandermonde with no determinant power.
        # u=x-y, v=y-z, w=z give a product-exponential normalization.
        z0 = (sp.Rational(2, 4)+sp.Rational(2, 8))/3
        self.assertEqual(z0, sp.Rational(1, 4))
        constant = sp.pi**6/z0
        # On the logarithmic end write y=(v+u)/x, z=v/x.
        # Vandermonde times Jacobian -> u du dv dx/x, Q -> u+2v.
        t = sp.Symbol("t", nonnegative=True)
        laplace = 2*constant*4/(1+t)**3  # dx/x = 2 d(log sqrt(x))
        self.assertEqual(laplace.subs(t, 0), 32*sp.pi**6)
        for j in range(6):
            m = (-1)**j*sp.diff(laplace, t, j).subs(t, 0)/(32*sp.pi**6)
            self.assertEqual(m, sp.rf(3, j))
        # Gaussian quadrature at large, finite top eigenvalue x.
        a, weights = np.polynomial.laguerre.laggauss(40)
        u, v = 2*a[:, None], a[None, :]
        for x in [64., 128., 256.]:
            vals = ((1-(u+v)/x**2)*(1-v/x**2)*2*u
                    * np.exp(-(u+v)*v/(2*x**2)))
            self.assertLess(float((u+v).max()), x*x)
            self.assertLess(abs(weights @ vals @ weights - 4), 50/x**2)
        # Normal derivative at e3 tensor e4 has six unit singular values.
        b = np.zeros((4, 3))
        b[3, 2] = 1
        corr = []
        for i, j in product(range(3), range(2)):
            y = np.zeros_like(b)
            y[i, j] = 1
            corr.append(np.concatenate([np.cross(b[k], y[m]) + np.cross(y[k], b[m])
                                        for k, m in planes]))
        corr = np.array(corr)
        close(corr @ corr.T, np.eye(6))

    def test_stabilizers(self):
        # For SU(n) flat tuples are diagonal with blocks of equal characters.
        def partitions(n, lim):
            if not n:
                yield []
            for i in range(1, min(n, lim)+1):
                for p in partitions(n-i, i):
                    yield [i]+p
        for n in range(2, 17):
            for p in partitions(n, n):
                s, u = sum(i*i for i in p)-1, len(p)-1
                gap = n*n-1-s-2*u
                self.assertGreaterEqual(gap, 0)
                self.assertEqual(gap == 0, n == 2 or len(p) == 1)
        # A nontoral commuting pair in SO(3). Its adjoint fixed space is zero.
        h = [np.diag([1, -1, -1]), np.diag([-1, 1, -1])]
        close(h[0] @ h[1], h[1] @ h[0])
        self.assertEqual(np.linalg.matrix_rank(np.vstack([a-np.eye(3) for a in h])), 3)
        # Count ranks of the twisted differential on a 2^4 box by its characters.
        for phases, fixed in ((np.zeros((3, 4)), 3),
                              (np.array([[0, 1, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0]]), 0)):
            rank = 0
            for t in phases:
                for k in np.ndindex((2,)*4):
                    q = np.exp(1j*np.pi*(np.array(k)+t/2))-1
                    m = np.array([q[i]*np.eye(4)[j]-q[j]*np.eye(4)[i]
                                  for i, j in planes])
                    rank += np.linalg.matrix_rank(m, tol=1.e-10)
            self.assertEqual(rank, 3*(3*16-fixed))

    def test_central_tube_curvature_and_action(self):
        rng = np.random.default_rng(120)
        d = maxwell["graph"](2)
        proj = np.linalg.pinv(d) @ d
        for n in (2, 3, 4):
            basis = op["su_generators"](n)
            h = len(basis)
            b = np.einsum("ma,aij->mij", rng.normal(size=(4, h)), basis)
            y = proj @ rng.normal(size=(64, h))
            ymat = np.einsum("xma,aij->xmij", y.reshape(16, 4, h), basis)
            k = np.stack([b[i] @ b[j]-b[j] @ b[i] for i, j in planes])
            cols = 2*np.einsum("aij,pij->pa", basis.conj(), k).real
            close(cols[0]@cols[5] - cols[1]@cols[4] + cols[2]@cols[3], 0.)
            target = (d@y).reshape(16, 6, h) + cols[None]/4
            close(np.linalg.norm(target)**2, np.linalg.norm(d@y)**2+np.linalg.norm(cols)**2)
            errs = []
            for g in [1.e-4, 1.e-6, 1.e-8]:
                curv, act = compact_curvature(g*ymat+np.sqrt(g)*b[None]/2, basis)
                err = np.linalg.norm(curv/g-target)/np.linalg.norm(target)
                errs.append(err)
                self.assertLess(abs(act/g**2/np.linalg.norm(target)**2-.5), 4*np.sqrt(g))
                self.assertLess(np.linalg.norm(4*np.mean(curv/g, axis=0)-cols),
                                40*np.sqrt(g))
            self.assertLess(errs[-1], .013*errs[0])

    def test_flat_pfaffian_and_saturation(self):
        # A sign holonomy in every direction cancels the spin cut on one real line.
        n, v = 2, 16
        axes = np.array(list(np.ndindex((n,)*4)))
        link = np.where(axes == n-1, -1., 1.)[..., None, None]
        dr, _ = op["overlap"](link, (n,)*4)
        a = op["spin_lift"](op["C"], v, 1) @ dr
        self.assertEqual(np.linalg.matrix_rank(a, tol=1.e-10), 4*v-4)
        rows = np.eye(4*v)[:4]
        phase, amp = op["source_pfaffian"](a, rows)
        close(abs(phase), 1.)
        # Removing four constant spin coordinates contributes V^-2.
        close(amp, float(log_sum(grid(n, np.zeros(4))[0][1:]))-2*np.log(v))
        # Genuine 2d real rotation with paired nonreal characters.
        theta = np.array([0.67, 0.31, -1.5, 1.7])
        u = np.exp(1j*(axes == n-1)*theta)[..., None, None]
        dr, _ = op["overlap"](op["realify"](u), (n,)*4)
        a = op["spin_lift"](op["C"], v, 2) @ dr
        phase, amp = op["log_pfaffian"](a)
        close(phase, 1)
        close(amp, float(sum(log_sum(grid(n, np.pi+q)[0]) for q in (theta, -theta))))
        for n in (2, 4, 8, 16):
            s0 = log_sum(grid(n, np.full(4, np.pi))[0])
            a0 = log_sum(grid(n, np.zeros(4))[1])
            for q in (theta, np.array([1.e-5, 0, 0, 0]), np.full(4, np.pi)):
                s, scalar = grid(n, q)
                rs = np.exp(log_sum(s)-s0)/np.dot(q, q)
                rb = np.exp(a0-log_sum(scalar))
                self.assertTrue(.001 < rs < 1, (n, rs))
                self.assertTrue(.002 < rb < 2, (n, rb))
            ratio = np.exp(log_sum(grid(n, np.zeros(4))[0][1:])-s0)
            self.assertTrue(.001 < ratio/(n*n) < 2)


    def test_matter_ward_reflection_and_square(self):
        pp = {s: (I+s*chir)/2 for s in (1, -1)}
        b = {s: -sp.I*s*sp.sqrt(2) for s in pp}
        ref = c*ga[3]
        self.assertEqual(ref*c.conjugate()*ref, -c)
        for s in pp:
            self.assertEqual(ref*pp[s].conjugate()*ref, pp[-s])
            self.assertEqual(b[-s], b[s].conjugate())
        p = sp.Matrix([2, -3, 5, 1])
        k = sp.Matrix([1, 4, -2, 3])
        h = -k-p
        slash = lambda x: sum((v*g for v, g in zip(x, ga)), sp.zeros(4))
        spin = sp.I*slash(p)*c.inv()/p.dot(p)
        for i, j in combinations_with_replacement(range(4), 2):
            z = I.col(i)+I.col(j)
            u_to_xi = sp.Matrix.vstack(*[b[s]*z.T*c*pp[s] for s in pp])
            xi_to_u = sp.Matrix.hstack(*[b[s]*pp[s]*sp.I*slash(p)*z for s in pp])
            u_cov = sp.Matrix([[0, 1], [1, 0]])/p.dot(p)
            cross = u_to_xi*spin - u_cov*xi_to_u.T
            self.assertTrue(cross.expand().is_zero_matrix)
            translation = (-sp.I*(z.T*c*slash(p)*z)[0]).expand()
            self.assertEqual((u_to_xi*xi_to_u).expand(), translation*sp.eye(2))
            bilinear = sum((pp[s]*z*z.T*pp[-s].T for s in pp), sp.zeros(4))
            contact = 2*sp.I*bilinear*c*slash(p)
            self.assertEqual((xi_to_u*u_to_xi-translation*I-contact).expand(), sp.zeros(4))
            self.assertEqual((contact*spin).expand(), -2*bilinear)
            for s in pp:
                varied = (-b[-s]*(h+p).dot(k)*z.T*c*pp[-s]
                          + (b[s]*pp[s]*slash(k)*z).T*c*slash(p))
                expected = b[s]*z.T*c*slash(k)*slash(h)*pp[-s]
                self.assertEqual((varied-expected).expand(), sp.zeros(1, 4))


if __name__ == "__main__":
    unittest.main(verbosity=2)
