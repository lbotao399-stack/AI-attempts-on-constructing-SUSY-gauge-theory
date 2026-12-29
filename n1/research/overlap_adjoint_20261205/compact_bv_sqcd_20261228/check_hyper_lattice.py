"""R action, ghost compensation and finite doubled lattice for full hypermultiplets."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

m = run_path(str(Path(__file__).with_name("hyper_model.py")))
FullHyper, cl, op = m["FullHyper"], m["cl"], m["op"]


def close(x, y, tol=3.e-11):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def rotation(alpha, a, b):
    U = np.array([[a, -b.conjugate()], [b, a.conjugate()]])
    R = block_diag(np.exp(1j*alpha)*U, np.exp(-1j*alpha)*np.eye(2))
    S = np.kron(R, cl["P"][0])+np.kron(R.conj(), cl["P"][1])
    O = block_diag(np.eye(4), np.array([
        [R[i, k]*R[j, l]-R[i, l]*R[j, k] for k, l in cl["pairs"]]
        for i, j in cl["pairs"]]))
    return S, O


class OnLattice(TestCase):
    def test_R(self):
        rng = np.random.default_rng(862)
        h = FullHyper.sqcd(2, 2)
        for _ in range(12):
            alpha = rng.normal()
            ab = rng.normal(size=2)+1j*rng.normal(size=2)
            a, b = ab/np.linalg.norm(ab)
            S, O = rotation(alpha, a, b)
            close(S.T@cl["lower"]@S, np.einsum("ab,bij->aij", O, cl["lower"]))
            close(O.T@cl["metric"]@O, cl["metric"])
            z = np.pad(rng.normal(size=8)+1j*rng.normal(size=8), (0, 8))
            v, M = cl["closure"](z)
            v2, M2 = cl["closure"](S@z)
            close(v2, np.linalg.solve(O.T, v))
            close(S@M@S.T, M2)
            r = np.diag(np.exp(-1j*alpha*np.diag(cl["G"])))
            spin = rng.normal(size=(4, h.d+h.n))
            rot = S@h.spin_slots(spin)
            close(h.spin_slots(h.restrict(rot)), rot)
            close(h.restrict(rot)[:, 2*h.d:], r@spin[:, 2*h.d:])
            phi = rng.normal(size=h.n)+1j*rng.normal(size=h.n)
            x, y = h.split(phi)
            phi2 = np.r_[np.exp(2j*alpha)*x, a*y-b.conjugate()*(h.J@y.conj())]
            close(np.linalg.norm(h.constraints(phi)), np.linalg.norm(h.constraints(phi2)))
            A = rng.normal(size=(4, h.d))
            B = h.vector_slots(A, phi)
            B2 = h.vector_slots(A, phi2)
            close(O@B, B2)
            close(v@B, v2@B2)
            # Endpoint invariance of the spin and one-translation ghost terms.
            close(((S@z)@cl["lower"][:4])@rot, (z@cl["lower"][:4])@h.spin_slots(spin))
            # Congruence on the actual color mass block, not its determinant only.
            U = np.array([[a, -b.conjugate()], [b, a.conjugate()]])
            P = block_diag(np.exp(1j*alpha)*np.kron(U, np.eye(h.d)),
                           np.exp(-1j*alpha)*np.eye(h.h))
            close(P.T@h.vertex(phi2)@P, h.vertex(phi))

    def test_whole_ap_box(self):
        rng = np.random.default_rng(624)
        h = FullHyper.sqcd(1, 1, unitary=True)
        shape = (2,)*4
        angles = .002*rng.normal(size=(16, 4))
        adj = np.ones((16, 4, 1, 1))
        links = op["realify"](np.exp(1j*angles)[..., None, None])
        phi = rng.normal(size=(16, h.n))+1j*rng.normal(size=(16, h.n))
        matrix = h.doubled(shape, adj, links, phi, .41)
        self.assertEqual(matrix.shape, (512, 512))
        close(matrix.T, -matrix)
        summed = h.doubled(shape, adj, links, phi, .41, summed=True)
        # overlap.py returns (eta,L) when summed=True.
        I = np.eye(64)
        K = np.eye(192)
        W = block_diag(np.kron([[1, 0], [-1, 1]], I),
                       np.kron([[1, 0], [-1, 1]], K))
        close(summed, W.T@matrix@W)
        p0, log0 = op["log_pfaffian"](matrix)
        self.assertAlmostEqual(abs(p0), 1.)
        x, y = h.split(phi)
        alpha = .36
        a, b = (1+1j)/2, (1-1j)/2
        phi2 = np.hstack((np.exp(2j*alpha)*x, a*y-b.conjugate()*y.conj()@h.J.T))
        m2 = h.doubled(shape, adj, links, phi2, .41)
        p1, log1 = op["log_pfaffian"](m2)
        close(p1, p0)
        close(log1, log0)


if __name__ == "__main__":
    main()
