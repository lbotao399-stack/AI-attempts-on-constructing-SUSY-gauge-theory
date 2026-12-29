"""Dense finite tests and the outward certificate in sqcd_matching.md."""
from fractions import Fraction as F
from math import prod
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

here = Path(__file__).resolve().parent
a = run_path(str(here/"sqcd_matching.py"))
op = a["op"]
dense = run_path(str(here/"check_overlap.py"))
cert = run_path(str(here/"sqcd_interval.py"))
alpha = .03470809424462


def close(x, y, tol=1.e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def background(n, shape, real, value):
    if n == 1:
        t = np.array([[[0, 1.], [-1., 0]]])/np.sqrt(2)
    else:
        t = op["realify"](op["su_generators"](n))
    d, w, _ = t.shape
    v = prod(shape)
    rng = np.random.default_rng(20261228+n+v)
    z = rng.normal(size=w)
    if not real:
        z = z+1j*rng.normal(size=w)
    g = .26
    h = np.tile(z, (v, 1))
    adj = np.broadcast_to(np.eye(d), (v, 4, d, d))
    dw = np.broadcast_to(np.eye(w), (v, 4, w, w))
    dg, _ = op["overlap"](adj, shape)
    dr, _ = op["overlap"](dw, shape)
    build = a["filtered_matrix"]
    empty = op["log_pfaffian"](build(dg, dr, h, t, 0., adj, shape, value))
    actual = op["log_pfaffian"](build(dg, dr, h, t, g/np.sqrt(2), adj, shape, value, summed=real))
    expected = a["pf_ratio"](shape, z, t, g, value)
    close(empty[0], 1)
    close(actual[0], 1)
    close(actual[1]-empty[1], expected)


class Matching(unittest.TestCase):
    def test_skew_determinant(self):
        for value in (0, alpha):
            background(1, (4, 2, 2, 2), False, value)
            background(2, (2, 2, 2, 2), True, value)
        background(2, (4, 2, 2, 2), False, alpha)
        background(3, (2, 2, 2, 2), False, alpha)

    def test_link_covariance(self):
        g = op["su_generators"](2)
        t = op["realify"](g)
        shape, v = dense["SHAPE"], dense["V"]
        u = dense["random_su"](2, 341, 2.e-5, (v, 4))
        h = dense["random_su"](2, 43, .88, (v,))
        b, c = op["adjoint"](h, g), op["realify"](h)
        rng = np.random.default_rng(431)
        phi = rng.normal(size=(v, 4))+1j*rng.normal(size=(v, 4))
        rotate = np.einsum("xij,xj->xi", c, phi)
        q, q1 = a["gram"](phi, t), a["gram"](rotate, t)
        close(q1, b @ q @ b.swapaxes(-1, -2))
        close(a["counterterm"](phi, t, .2, .1, .03), a["counterterm"](rotate, t, .2, .1, .03))
        def make(links, scalar):
            adj = op["adjoint"](links, g)
            dg = op["overlap"](adj, shape)[0]
            dr = op["overlap"](op["realify"](links), shape)[0]
            close(a["filtered_matrix"](dg, dr, scalar, t, .2, adj, shape, 0),
                  op["sqcd_matrix"](dg, dr, scalar, t, .2))
            return a["filtered_matrix"](dg, dr, scalar, t, .2, adj, shape, alpha)
        old = make(u, phi)
        new = make(dense["links_gauge"](u, h), rotate)
        i = 4*3*v
        j = 4*4*v
        for start, mat in ((0, b), (i, b), (2*i, c), (2*i+j, c)):
            block = dense["transform"](mat)
            s = slice(start, start+len(block))
            old[s, :] = block @ old[s, :]
            old[:, s] = old[:, s] @ block.T
        close(new, old)

    def test_quartic_tensor(self):
        rng = np.random.default_rng(117)
        for n in (2, 3, 4):
            t = op["su_generators"](n)
            h = 1j*op["realify"](t)
            e = h.shape[1]
            z = rng.normal(size=e)+1j*rng.normal(size=e)
            mu = np.einsum("i,aij,j->a", z.conj(), h, z).real
            q = a["gram"](z, h.imag)
            m = q.real
            u = np.sqrt(2)*np.r_[z.real, z.imag]
            r = op["realify"](h)
            gradient = (r @ u).T
            hd = gradient @ gradient.T+np.einsum("a,aij->ij", mu, r)
            close(gradient.T @ gradient, m)
            close(np.trace(hd), np.trace(q))
            close(np.trace(q @ q)-np.trace(m @ m), n*mu@mu)
            c = (n*n-1)/(2*n)
            close(np.trace(q @ q)-(.75*np.trace(m @ m)+.25*np.trace(hd @ hd)),
                  ((3*n-1)/2-c)*(mu @ mu))
            # On D-flat space the positive scalar and transverse spectra agree.
            v = z.real
            jac = (r @ (np.sqrt(2)*np.r_[v, np.zeros_like(v)])).T
            close(a["gram"](v, h.imag), jac.T @ jac)
            x = rng.normal(size=2*e)
            eps = 1.e-3
            def action(u):
                vals = (r @ u) @ u/2
                return vals @ vals/2
            f0 = action(u)
            even = lambda step: (action(u+step*x)+action(u-step*x)-2*f0)/step**2
            close((4*even(2*eps)-even(4*eps))/3, x @ hd @ x, 5.e-8)

    def test_gauss_rule(self):
        i, j = a["coefficients"](20)
        u, v = a["coefficients"](30)
        close(i, u)
        close(j, v)
        close((i[0], j[0]), (.1223632349259, .03030194091073))
        answer = a["matched"](26)
        close(answer, (alpha, .007522457093492))
        for z in (.001, .1, 3., 40.):
            for filt in (0, alpha):
                raw, rem = a["potential"](z, filt, n=18)
                ii, jj = [np.polynomial.polynomial.polyval(filt, h) for h in (i, j)]
                close(raw-rem, 2*z*ii-z*z*jj, 5.e-9)
                self.assertGreater(rem, .0009*z*z*z/(4+z))

    def test_enclosure(self):
        for n in (16, 32):
            lower, upper = cert["grid"](n)
            v = 2*np.sin(np.pi*np.arange(2*n+1)/(4*n))**2
            self.assertTrue(np.all(lower-1.e-14 <= v) and np.all(v <= upper+1.e-14))
            total = 0
            for ids, wt in cert["boxes"](n):
                self.assertTrue(all(np.all(x <= y) for x, y in zip(ids, ids[1:])))
                total += int(wt.sum())
            self.assertEqual(total, n**4)
        x, y, z = cert["verify"]()
        self.assertGreater(min(x, y), F(1, 1000))
        self.assertGreater(z, F(9, 10000))
        print("Certified lower sums:", x, y, z)


if __name__ == "__main__":
    unittest.main()
