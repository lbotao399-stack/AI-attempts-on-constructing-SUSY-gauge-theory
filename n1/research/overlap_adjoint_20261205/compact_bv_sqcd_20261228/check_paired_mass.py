"""Real AP links and synthetic Ginsparg-Wilson blocks with chiral zero modes."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm

op = run_path(str(Path(__file__).with_name("overlap.py")))
rng = np.random.default_rng(101698)


def close(x, t, tol=5.e-10):
    np.testing.assert_allclose(x, t, rtol=tol, atol=tol)


def pair(D, b, U):
    # Two copies with chiral mass -i b U. In order eta,chi in each copy.
    r = len(U)
    n = len(D)//(4*r)
    C = op["spin_lift"](op["C"], n, r)
    cp, cm = op["CP"], op["CM"]
    m = -1j*b@U
    xy = np.kron(np.eye(n), np.kron(cp, m)+np.kron(cm, m.conj()))
    xy = np.tile(xy, (2, 2))
    A = block_diag(C@D, -C)
    return np.block([[A, xy], [-xy.T, A]])


def compare(D, b, U, phase):
    A = pair(D, b, U)
    n = len(D)//(4*len(b))
    p, logabs = op["log_pfaffian"](A)
    P = D.conj().T@D
    B = np.kron(np.eye(4*n), b)
    I = np.eye(len(D))
    s, target = np.linalg.slogdet(P+B@B@(I-P))
    close(s, 1.)
    close(logabs, target/2)
    close(p, phase)
    s, direct = np.linalg.slogdet(D+(I-D)@B)
    close(s, 1.)
    close(direct, logabs)
    return logabs


def special(index):
    # A finite real GW test module, no claim that a tiny Wilson lattice has flux.
    if index not in [-4, -2, 0, 2, 4]:
        raise ValueError(index)
    blocks = [np.diag([0., 0., 1., 1.] if index > 0 else [1., 1., 0., 0.])
              for _ in range(abs(index)//2)]
    # V mixing with real skew vector generator anticommutes with chirality.
    # Require C-transpose symmetry for this test module.
    d = np.array([[.8, 0., .4, 0.], [0., .8, 0., .4],
                  [-.4, 0., .8, 0.], [0., -.4, 0., .8]])
    return block_diag(*(blocks+[d]*(2-len(blocks))))


class Paired(TestCase):
    def test_sign_lattice(self):
        shape = (2,)*4
        a = rng.normal(size=(16, 4, 2, 2))*.0003
        links = expm(a-a.swapaxes(-1, -2))
        D = op["overlap"](links, shape)[0]
        u = expm(np.array([[.64j, .34], [-.34, .64j]]))
        for m in [.25, 1., 2.2]:
            old = compare(D, m*np.eye(2), u, 1.)
            if m == 1.:
                close(old, 0.)
            else:
                self.assertGreater(abs(old), 1.)
        x = np.eye(2)*20.
        det = compare(D, x, u, 1.)-len(D)*np.log(20.)
        self.assertGreater(det, np.linalg.slogdet(np.eye(len(D))-D)[1])

    def test_anomalous_character(self):
        for ind in [-4, -2, 0, 2, 4]:
            d = special(ind)
            c = np.kron(np.eye(2), op["C"])
            G = np.kron(np.eye(2), op["CHI"])
            close(d.T@c, c@d)
            close(d@G+G@d, 2*d@G@d)
            close(np.trace(G@(np.eye(8)-d)), ind)
            for r in [1, 2, 3]:
                x = rng.normal(size=(r, r))+1j*rng.normal(size=(r, r))
                u = expm(x-x.conj().T)
                D = np.kron(d, np.eye(r))
                for b in [np.eye(r), np.diag(np.linspace(.31, 1.73, r))]:
                    v = compare(D, b, u, np.linalg.det(u)**ind)
                    if np.array_equal(b, np.eye(r)):
                        close(v, 0.)
                    compare(D, b, np.eye(r), 1.)
                    angle = .53
                    compare(D, b, np.exp(-1j*angle)*u,
                            np.linalg.det(u)**ind*np.exp(-1j*angle*ind*r))

    def test_full_lift(self):
        d = special(2)
        x = rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2))
        x -= x.conj().T
        V, A = x.real, 1j*x.imag
        G = np.kron(np.eye(2), op["CHI"])
        I = np.eye(8)
        T = np.block([[G@(I-d), G], [G@d, np.zeros_like(d)]])
        W = expm(np.kron(np.eye(16), V)+np.kron(T, A))
        Q = np.hstack((np.eye(16), np.eye(16)))
        R = np.kron((I+G)/2, expm(x))+np.kron((I-G)/2, expm(x).conj())
        close(Q@W, R@Q)
        c = np.kron(np.eye(2), op["C"])
        D = np.kron(block_diag(c@d, -c), np.eye(2))
        close(W.T@D@W, D)
        close(np.linalg.det(W), np.linalg.det(expm(x))**2)


if __name__ == "__main__":
    main()
