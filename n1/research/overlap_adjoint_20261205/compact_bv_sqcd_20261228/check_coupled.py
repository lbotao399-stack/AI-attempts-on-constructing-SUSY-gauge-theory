"""Checks of the coupled box, mass normalization and cubic vacuum examples.

The small group and moment comparisons are diagnostics. No numerical
quadrature is used by the stationarity or continuum proofs.
"""
from itertools import combinations_with_replacement, product
from os import environ
from pathlib import Path
from runpy import run_path
import unittest

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    environ[variable] = "1"

import numpy as np
from scipy.linalg import expm
from scipy.special import beta

HERE = Path(__file__).resolve().parent
op = run_path(str(HERE / "overlap.py"))
calc = run_path(str(HERE / "coupled.py"))["calculate"]
V, SHAPE = 16, (2,)*4
gens, real, ad = (op[k] for k in ("su_generators", "realify", "adjoint"))
spin, C, pf = (op[k] for k in ("spin_lift", "C", "log_pfaffian"))
make, polar = op["sqcd_matrix"], op["overlap"]


def close(a, b, tol=1.e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def rank(rows):
    if not rows:
        return 0
    x, y = rows[0]
    return 1+int(any(x*b != y*a for a, b in rows))


def isolated(rows):
    return sum(rank(rows) > rank(rows[:i]+rows[i+1:]) for i in range(len(rows)))


class Coupled(unittest.TestCase):
    def test_marginal_counts(self):
        cases = [(1, 0), (0, 1), (1, 1), (2, 1), (-1, 2)]
        self.assertEqual(isolated(cases[:2]), 2)
        self.assertEqual(isolated(cases[:3]), 0)
        self.assertEqual(isolated([cases[0], cases[1], cases[1]]), 1)
        ties = 0
        # All central two-dimensional charge systems with up to five planes
        # in this list, including repeated weights. Enumerate lost planes.
        for count in range(1, 6):
            for full in combinations_with_replacement(cases, count):
                for retain in product((False, True), repeat=count):
                    if all(retain):
                        continue
                    sub = [v for v, bit in zip(full, retain) if bit]
                    loss = count-len(sub)-(rank(full)-rank(sub))
                    self.assertGreaterEqual(loss, 0)
                    if loss == 0:
                        self.assertEqual(isolated(full)-isolated(sub), count-len(sub))
                        ties += 1
        self.assertGreater(ties, 50)

    def test_reduced_integrals(self):
        for group, f, rho in (("U1", 1, 1.), ("U1", 2, 1.), ("U1", 5, .4),
                              ("SU2", 1, 1.), ("SU2", 2, 1.), ("SU2", 3, .3)):
            ref = calc(group, f, rho, 14)
            approx = calc(group, f, rho, 10)
            for key in ("J_c", "X", "L", "D", "H"):
                close(ref[key], approx[key], 1.e-7)
            for key in ("gauge_error", "scalar_error"):
                self.assertLess(abs(ref[key]), 2.e-9)
            step = 1.e-4*rho
            # Independent finite derivative of the normalized input mass.
            values = [calc(group, f, rho+d, 10)["J_c"] for d in (-step, step)]
            close((np.log(values[0])-np.log(values[1]))/(2*step), ref["X"], 1.e-7)
            if group == "SU2" and f == 1:
                close([ref["J_c"], ref["H"], ref["L"]],
                      [380.139024825868, 3.994536575686, 2.005463424314], 1.e-9)
            if group == "U1" and f == 1:
                close(ref["J_c"], 8*np.pi**2)
            print(f"{group} {f} pairs, rho={rho}: J={ref['J_c']:.10g}, "
                  f"gauge={ref['gauge_error']:.3g}, scalar={ref['scalar_error']:.3g}")

    def test_angular_inputs(self):
        rng = np.random.default_rng(203)
        for f in (1, 2, 4):
            z = rng.normal(size=(24000, 2, 2*f, 2)) @ np.array([1., 1j])
            norm = np.sum(abs(z)**2, axis=(1, 2))
            moment = np.einsum("nij,aik,nkj->na", z.conj(), 1j*gens(2), z)
            u = 4*np.sum(moment.real**2, axis=1)/norm**2
            eig = np.linalg.eigvalsh(z@z.swapaxes(1, 2).conj())
            close(u, ((eig[:, 1]-eig[:, 0])/norm)**2)
            self.assertLess(np.max(abs(moment.imag)), 1.e-12)
            for k in (1, 2, 3):
                expected = beta(1.5+k, 2*f-1)/beta(1.5, 2*f-1)
                self.assertLess(abs(np.mean(u**k)-expected), .006)
        # Direct Lie brackets and norm of the same generators.
        b = rng.normal(size=(3, 4))
        mat = np.einsum("ik,ipq->kpq", b, gens(2))
        curvature = sum(2*np.linalg.norm(mat[i]@mat[j]-mat[j]@mat[i])**2
                        for j in range(4) for i in range(j))
        l1, l2, l3 = np.linalg.eigvalsh(b@b.T)[::-1]
        close(curvature, l1*l2+l2*l3+l3*l1)
        close(np.sum(abs(mat@z[0])**2), np.sum(b**2)*norm[0]/4)

    def test_box_scaling(self):
        rng = np.random.default_rng(305)
        t = gens(2)
        generator = real(t)
        b = rng.normal(size=(4, 3))
        bmat = np.einsum("ma,aij->mij", b, t)
        z = rng.normal(size=4)+1j*rng.normal(size=4)
        xi = rng.normal(size=(V, 4))+1j*rng.normal(size=(V, 4))
        xi -= xi.mean(axis=0)
        local = rng.normal(size=(V, 4, 3))
        y = np.einsum("vma,aij->vmij", local, t)
        expected = op["kinetic"](np.tile(np.eye(4), (V, 4, 1, 1)), SHAPE, xi)
        expected += np.linalg.norm(real(bmat)@z)**2
        # Also include both the mass and cubic-independent D-term.
        expected += .7*np.vdot(z, z).real+.5*np.linalg.norm(op["moment"](z[None], generator))**2
        errors = []
        for g in (1.e-5, 1.e-7, 1.e-9):
            phi = xi+z/(2*np.sqrt(g))
            links = expm(np.sqrt(g)*bmat/2+g*y)
            action = op["kinetic"](real(links), SHAPE, phi)
            action += .7*g/4*np.linalg.norm(phi)**2
            action += .5*g*g*np.linalg.norm(op["moment"](phi, generator))**2
            errors.append(abs(action-expected))
        self.assertLess(errors[-1], .02*errors[0])
        self.assertLess(errors[-1], .01)


    def test_heavy_and_conjugate(self):
        rng = np.random.default_rng(179)
        t = gens(2)
        z = rng.normal(size=(V, 4))+1j*rng.normal(size=(V, 4))
        u = expm(1.e-5*np.einsum("vma,aij->vmij", rng.normal(size=(V, 4, 3)), t))
        dg, _ = polar(ad(u, t), SHAPE)
        dw, _ = polar(real(u), SHAPE)
        p0, log0 = pf(spin(C, V, 3)@dg)
        p1, log1 = pf(spin(C, V, 4)@(np.eye(len(dw))-dw))
        scale = 2*V*4
        ident = np.tile(np.eye(4), (V, 1, 1))
        mass = 1.e10
        a = make(dg, dw, z/mass, real(t), .4, hessian=mass*ident, summed=True)
        a[-len(dw):, :] /= np.sqrt(mass)
        a[:, -len(dw):] /= np.sqrt(mass)
        phase, logpf = pf(a)
        close(p0*p1, 1.)
        close(phase, 1.)
        self.assertLess(abs(logpf-(log0+log1-scale*np.log(2))), 2.e-6)
        # Check entrywise conjugation rather than reality inferred from a
        # nearly real numerical Pfaffian. Add a complex symmetric Hessian.
        hess = rng.normal(size=(V, 4, 4))+1j*rng.normal(size=(V, 4, 4))
        hess += hess.swapaxes(1, 2)
        a = make(dg, dw, z, real(t), .4, hessian=hess)
        b = make(dg, dw, z.conj(), real(t), .4, hessian=hess.conj())
        jspin = -C@op["CHI"]
        transform = np.zeros_like(a)
        begin = 0
        for color, sign in ((3, -1), (3, -1), (4, 1), (4, 1)):
            j = sign*spin(jspin, V, color)
            sl = slice(begin, begin+len(j))
            transform[sl, sl] = j
            begin += len(j)
        close(transform.T@b@transform, a.conj())
        self.assertGreater(np.linalg.norm(b-a.conj()), 1.)

    def test_explicit_cubic_alternatives(self):
        # With the wrong coefficient there really is a nonzero flat solution.
        q = np.zeros((3, 2), complex)
        q[0, :] = 1
        t = -q.conj().T
        s = np.array([[1, -1], [-1, 1]])
        m = t@q
        close(q@s, 0)
        close(s@t, 0)
        close(q@q.conj().T-t.conj().T@t, 0)
        close(m.T+s**2, 0)
        coef = np.array([[1, 1], [1, 2]])
        self.assertGreater(np.linalg.norm(m.T+coef*s**2), .5)
        for i, j in product(((0,), (1,), (0, 1)), repeat=2):
            self.assertEqual(np.linalg.matrix_rank(coef[np.ix_(i, j)]), min(len(i), len(j)))
        for n in range(2, 15):
            for lam in (.01, .75, 9.):
                roots = np.roots([1, 1, 2*lam/n])
                self.assertLess(max(roots.real), 0)
                self.assertTrue(all(abs(k*roots[0]+(n-k)*roots[1]) > 1.e-5
                                    for k in range(n+1)))
        for n in range(4, 12):
            self.assertTrue(all(k % n != 0 for k in (1, 2, 3)))

    def test_quadratic_detectors(self):
        rng = np.random.default_rng(2026)
        for k in (1, 2, 3, 5):
            a = np.diag(1+rng.random(k))
            j = np.kron(np.array([[0., 1.], [-1., 0.]]), np.eye(k))
            for symp in (True, False):
                root = np.kron(np.eye(2), a) if symp else a
                sz = len(root)
                z = rng.normal(size=(sz, sz))+1j*rng.normal(size=(sz, sz))
                z = root@np.linalg.qr(z)[0]
                a0 = z@z.conj().T
                b = j if symp else np.eye(k)
                close(b.T@a0.conj()@b, a0)
                close(np.linalg.norm(z.T@b@z)**2, np.trace(a0@a0))


if __name__ == "__main__":
    unittest.main()
