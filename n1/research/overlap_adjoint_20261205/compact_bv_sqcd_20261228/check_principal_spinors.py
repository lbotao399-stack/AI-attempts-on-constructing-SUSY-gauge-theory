"""Physical principal vs summed matter at complex D-flat vacua."""
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm

q = run_path(str(Path(__file__).with_name("check_principal_filter.py")))
C, gamma = q["op"]["C"], q["op"]["GAMMA"]
shape, V = q["shape"], q["V"]
lift, color = q["lift"], q["color"]
d = q["d0"]
rng = np.random.default_rng(752138)


def normal():
    u = np.zeros((4, 3), complex)
    u[0, 0] = u[3, 1] = 1.
    u[1, 2], u[2, 2] = 1/np.sqrt(2), 1j/np.sqrt(2)
    return u


def close(x, y=0., tol=1.e-10):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def test_frame(u):
    n, m = u.shape
    chi = q["op"]["spin_lift"](C, V, n)
    rows = lift(u).conj().T
    # Independent computation in the original psi = U L - chi variables.
    a = q["remaining"](color(d, n), n, u, np.eye(n))
    p = 4*V*m
    M = np.block([[np.eye(p), -rows],
                  [np.zeros((p, p)), rows]])
    actual = M@np.linalg.inv(a)@M.T
    B = rows@rows.T
    J = np.eye(p)-B@B.conj()
    close(J, rows@(np.eye(len(chi))-rows.T@rows.conj())@rows.conj().T)
    K = color(d@np.linalg.inv(np.eye(len(d))-d), m)
    Ki = color(np.linalg.inv(d)-np.eye(len(d)), m)
    ci = color(np.kron(np.eye(V), np.linalg.inv(C)), m)
    close(K@Ki, np.eye(p))
    close(B@K@B, (np.eye(p)-J)@K)
    pred = np.block([[Ki+B-J@K, J@K], [J@K, -B-J@K]])@block_diag(ci, ci)
    close(pred.T, -pred)
    close(actual, pred)
    summed = np.hstack((np.eye(p), np.eye(p)))
    close(summed@actual@summed.T, Ki@ci)
    close((summed@actual)[:, p:], -B@ci)
    return J


class Corners(TestCase):
    def test_three_normals(self):
        J = test_frame(normal())
        close(J, np.kron(np.eye(4*V), np.diag([0., 0., 1.])))
        x = rng.normal(size=(3, 3))+1j*rng.normal(size=(3, 3))
        J1 = test_frame(normal()@expm(x-x.conj().T))
        close(np.trace(J1), 4*V)

    def test_partial_angles(self):
        for n, m in [(5, 2), (3, 1), (3, 3)]:
            x = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
            J = test_frame(expm(x-x.conj().T)[:, :m])
            ev = np.linalg.eigvalsh(J)
            if n > m:
                self.assertGreater(ev[-1], .01)
                self.assertLess(ev[-1], 1.)
            else:
                close(ev)

    def test_corners(self):
        k = np.array([.77, -.72, 1.1, .19])
        for e in product((0, 1), repeat=4):
            gk = 1j*np.tensordot((-1.)**np.array(e)*k, gamma, axes=1)
            cn = max(1, 2*sum(e)-1)
            expect = -2*cn*gk/(k@k)
            err = 1.e2
            for h in [.04, .02, .01, .005]:
                p = np.pi*np.array(e)+h*k
                b = 3-np.cos(p).sum()
                S = 1j*np.tensordot(np.sin(p), gamma, axes=1)
                W = b*np.eye(4)+S
                D = (np.eye(4)+W/np.sqrt(b*b+np.sin(p)@np.sin(p)))/2
                K = D@np.linalg.inv(np.eye(4)-D)
                Ki = np.linalg.inv(D)-np.eye(4)
                z = -h*K if any(e) else h*Ki
                residual = h*Ki if any(e) else h*K
                self.assertLess(np.linalg.norm(residual), 2*h*h)
                nxt = np.linalg.norm(z-expect)
                self.assertLess(nxt, .3*err)
                err = nxt

    def test_matter_hessian(self):
        # Opposite chiral pairing of the BV Hessian survives the projection.
        q0 = rng.normal(size=4)+1j*rng.normal(size=4)
        x = np.r_[q0[:2], 0., 0.]
        y = q0-x
        K = -8*(np.outer(x, y)+np.outer(y, x))
        U = lift(normal(), volume=1)
        close(U.conj().T@color(K, 4)@U.conj(), color(K, 3))


if __name__ == "__main__":
    main()
