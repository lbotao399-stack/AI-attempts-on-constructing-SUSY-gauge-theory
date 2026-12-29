"""Quaternionic light projections on Higgs and mixed branches of SQCD."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import null_space, orth

m = run_path(str(Path(__file__).with_name("hyper_model.py")))
cl = m["cl"]


def close(x, y, tol=7.e-11):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def frames(h, phi):
    L, D = h.orbit(phi), h.jacobian(phi)
    cartan = null_space(L)
    cols = np.r_[np.arange(h.d, h.n), np.arange(h.n+h.d, 2*h.n)]
    R = null_space(np.vstack((D, L.T))[:, cols])
    U = orth(R[:h.h]+1j*R[h.h:], rcond=1.e-10)
    # Quaternionic Gram-Schmidt on the complex subspace using ambient J.
    u, v = [], []
    while U.shape[1]:
        a = U[:, 0]
        b = h.J@a.conj()
        u.append(a)
        v.append(b)
        rest = U-np.outer(a, a.conj()@U)-np.outer(b, b.conj()@U)
        U = np.linalg.svd(rest, full_matrices=False)[0][:, :U.shape[1]-2]
    qr = np.column_stack(u+v)
    return cartan, qr


def projection(h, C, U):
    return m["block_diag"](C, C, U)


def map_spin(P, psi):
    return np.vstack((psi[:2]@P.conj(), psi[2:]@P))


def contact(h, M, x):
    return h.restrict(M@h.spin_slots(x))


class Tangent(TestCase):
    def test_projections(self):
        rng = np.random.default_rng(229)
        for n, f, p, un in [(1, 2, 1, True), (3, 3, 1, False), (3, 4, 2, True),
                            (2, 3, 2, False)]:
            h, phi = m["flat_pair"](n, f, p, un)
            C, U = frames(h, phi)
            k, r = C.shape[1], U.shape[1]//2
            self.assertEqual(2*k+4*r, m["branches"](n, f, un)[p])
            I = np.eye(r)
            J0 = np.kron(np.array([[0, -1], [1, 0]]), I)
            close(U.conj().T@U, np.eye(2*r))
            close(h.J@U.conj(), U@J0)
            P = projection(h, C, U)
            close(h.vertex(phi)@P, 0.)
            # The light algebra can have dimension zero.
            light = m["FullHyper"](np.zeros((k,)*3), np.zeros((k, 2*r, 2*r)), J0)
            for _ in range(6):
                z = np.pad(rng.normal(size=8)+1j*rng.normal(size=8), (0, 8))
                _, M = cl["closure"](z)
                T = z@cl["lower"]
                psi = rng.normal(size=(4, h.d+h.n))+1j*rng.normal(size=(4, h.d+h.n))
                pp = map_spin(P, psi)
                # The dual inclusion is the transpose of the projected primal map.
                theta = rng.normal(size=pp.shape)+1j*rng.normal(size=pp.shape)
                inc = np.vstack((theta[:2]@P.conj().T, theta[2:]@P.T))
                close(map_spin(P, contact(h, M, inc)), contact(light, M, theta))
                ell, ell0 = T@h.spin_slots(psi), T@light.spin_slots(pp)
                close(ell[:4, :h.d]@C, ell0[:4, :k])
                close(ell[5, h.d:]@U.conj(), ell0[5, k:])
                close(ell[8, h.d:]@U, ell0[8, k:])
                # Differential of the internal supersymmetry shift in an
                # arbitrary direction has zero projection at the vacuum.
                dv = rng.normal(size=h.n)+1j*rng.normal(size=h.n)
                zero = np.zeros((4, h.d))
                X = h.vector_slots(zero, phi)
                Y = h.vector_slots(zero, dv)
                dF = h.bracket(X[:, None], Y[None, :])+h.bracket(Y[:, None], X[None, :])
                dpsi = .5*np.einsum("abi,abj->ij", cl["two"]@z, dF)
                close(map_spin(P, h.restrict(dpsi)), 0.)
                # The bounded tangent part of the chiral mass has no light block.
                dt = P[h.d:, k:]@theta[0, k:]
                close(P.T@h.vertex(dt)@P, 0.)


    def test_curved_hyper_branch(self):
        # At this mixed SU(3) point the tangent change in Q along flavor
        # three has a nonvanishing quadratic moment. Keep the true graph.
        h, phi = m["flat_pair"](3, 3, 1)
        C, U = frames(h, phi)
        P = projection(h, C, U)
        a = phi[:h.d]
        q0, b = np.eye(9)[0], np.eye(9)[3]
        d = np.eye(9)[6]
        close(phi, h.from_pair(a, q0, b))
        tangent = h.from_pair(0*a, d, 0*b)
        close(P[h.d:, C.shape[1]:]@P[h.d:, C.shape[1]:].conj().T@tangent, tangent)
        close(h.jacobian(phi)@(np.sqrt(2)*np.r_[tangent.real, tangent.imag]), 0.)
        rng = np.random.default_rng(2837)
        normal = rng.normal(size=h.n)+1j*rng.normal(size=h.n)
        z = np.pad(rng.normal(size=8), (0, 8))
        expected = h.jacobian(phi)@(np.sqrt(2)*np.r_[normal.real, normal.imag])
        errors = []
        for s in (20., 80., 320.):
            q = np.cos(1/s)*q0+np.sin(1/s)*d
            exact = h.from_pair(a, q, b)
            close(h.constraints(exact), 0.)
            close(h.constraints(s*phi+tangent), h.constraints(tangent), 1.e-9)
            self.assertGreater(np.linalg.norm(h.constraints(tangent)), .1)
            point = s*exact+normal/s
            err = np.linalg.norm(h.constraints(point)-expected)
            B = h.vector_slots(np.zeros((4, h.d)), point)
            F = h.bracket(B[:, None], B[None, :])
            spin = .5*np.einsum("abi,abj->ij", cl["two"]@z, F)
            errors.append(err+np.linalg.norm(map_spin(P, h.restrict(spin))))
        self.assertLess(errors[-1], errors[0]/8)
        self.assertLess(errors[1], errors[0]/2)


if __name__ == "__main__":
    main()
