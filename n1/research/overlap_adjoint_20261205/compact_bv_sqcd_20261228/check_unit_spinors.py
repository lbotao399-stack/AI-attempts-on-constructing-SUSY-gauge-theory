"""Invert the full normalized heavy pair before projecting either spinor."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm, null_space

q = run_path(str(Path(__file__).with_name("check_principal_spinors.py")))
d, V, data = q["d"], q["V"], q["q"]
color, lift, C, close = q["color"], q["lift"], q["C"], q["close"]
op = data["op"]
rng = np.random.default_rng(77362)


def unit(a):
    x = rng.normal(size=(a, a))+1j*rng.normal(size=(a, a))
    return expm(x-x.conj().T)


def compare(U, b=1.):
    n, m = U.shape
    k = n-m
    S = null_space(U.conj().T)@unit(k)
    Y = -1j*b*S.conj().T
    g = np.kron(np.eye(V), C)
    gluino = block_diag(color(g@d, k), -color(g, k))
    fermion = block_diag(color(g@d, n), -color(g, n))
    f = np.kron(np.eye(V), np.kron(op["CP"], Y)+np.kron(op["CM"], Y.conj()))
    f = np.tile(f, (2, 2))
    A = np.block([[gluino, f], [-f.T, fermion]])
    phase, logabs = op["log_pfaffian"](A)
    close(phase, 1.)
    I = np.eye(4*V)
    close(logabs, m*op["log_pfaffian"](g@d)[1]+k*np.linalg.slogdet(d+b*(I-d))[1])
    R = lift(U).conj().T
    B = R@R.T
    J = np.eye(len(B))-B@B.conj()
    K = d@np.linalg.inv(I-d)
    Ki = np.linalg.inv(K)
    S0 = np.linalg.inv(K-b*b*Ki)
    F = K@S0@K-K
    close(F, b*b*S0)
    if b == 1.:
        close(F, -.5*(d-d.conj().T))
    G = J@color(F, m)
    pred = np.block([[color(Ki, m)+B+G, -G], [-G, -B+G]])
    rows = block_diag(R, R)
    actual = rows@np.linalg.inv(A)[-len(fermion):, -len(fermion):]@rows.T
    close(actual@block_diag(color(g, m), color(g, m)), pred)
    return np.linalg.norm(G)


class UnitSpinors(TestCase):
    def test_so5(self):
        self.assertGreater(compare(q["normal"]()), .5)
        close(compare(np.eye(4)[:, 1:]), 0.)

    def test_other_masses(self):
        for b in [.13, 1., 3.]:
            self.assertGreater(compare(unit(3)[:, :2], b), .001)

    def test_mass_limits(self):
        D = d
        I = np.eye(len(D))
        K = D@np.linalg.inv(I-D)
        X = np.linalg.inv(K)
        for b in [.1, 1., 80.]:
            F = b*b*np.linalg.inv(K-b*b*X)
            W = D.conj().T@D
            close(F, -.5*b*b*(D-D.conj().T)@np.linalg.inv(W+b*b*(I-W)))
        close(1.e12*np.linalg.inv(K-1.e12*X), -K, 1.e-9)


if __name__ == "__main__":
    main()
