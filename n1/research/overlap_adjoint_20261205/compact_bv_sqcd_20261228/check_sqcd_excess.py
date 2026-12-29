"""Opposite-chirality Gram formula with arbitrary quaternionic blocks."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, null_space

bp = run_path(str(Path(__file__).with_name("check_sqcd_pole.py")))
close = bp["close"]
rng = np.random.default_rng(2812)
J = np.array([[0., 1.], [-1., 0.]])


def symp(n):
    return np.kron(np.eye(n), J)


def quat(n, m):
    x = rng.normal(size=(2*n, 2*m))+1j*rng.normal(size=(2*n, 2*m))
    return (x+symp(n)@x.conj()@symp(m).T)/4


def kinetic(n, a, p):
    D = np.eye(4*n)
    D[:2*a, :2*a] = 0.
    D[2*n:2*n+2*p, 2*n:2*n+2*p] = 0.
    for i in range(a, n):
        d = .15+.6*i/n
        q = np.sqrt(d*(1.-d))
        idx = [2*i, 2*i+1, 2*n+2*i, 2*n+2*i+1]
        D[np.ix_(idx, idx)] = np.kron([[d, q], [-q, d]], np.eye(2))
    return D


def mixed(poly, v):
    return sum((-1)**(v-m)*poly(set(S)) for m in range(v+1)
               for S in combinations(range(v), m))


def test_form(n, L, a, p, deficient=False):
    v = L-a+p
    D = kinetic(n, a, p)
    C = block_diag(-symp(n), symp(n))
    gamma = np.kron(np.diag([1., -1.]), np.eye(2*n))
    close(C@D, D.T@C)
    close(gamma@D+D@gamma, 2*D@gamma@D)
    X = quat(n, L)
    if deficient:
        X[:2] = 0.
    X0 = X[:2*a]
    Z = null_space(X0)
    vals = np.linalg.svd(D, compute_uv=False)
    pred = np.sqrt(np.prod(vals[vals>1.e-10]))
    T = np.linalg.pinv(D)
    K = T-T@D
    close(K+K.conj().T)
    close(K@gamma+gamma@K)
    A = np.eye(2*n)[:, :2*p]
    W = np.hstack((A, K[2*n:, :2*n]@X@Z))
    G0 = X0@X0.conj().T
    Y = [quat(n, n) for _ in range(v)]
    U = [y@y.conj().T for y in Y]
    source = lambda S: sum((U[i] for i in S), np.zeros((2*n, 2*n)))
    def direct(S):
        R = block_diag(np.zeros((2*n, 2*n)), source(S))
        I = np.eye(4*n)
        B = np.block([[C@(D-I), C], [C, C@(R-I)]])
        cross = 1j*np.vstack((np.zeros((4*n, 2*L)), C[:, :2*n]@X))
        M = np.block([[B, cross], [-cross.T, np.zeros((2*L, 2*L))]])
        # Positive chirality has spin form -J and oriented kernel factor (-1)^L.
        return (-1)**L*bp["integrate"](M)
    def gram(S):
        G = W.conj().T@source(S)@W
        return pred*np.sqrt(abs(np.linalg.det(G0)*np.linalg.det(G)))
    value = mixed(direct, v)
    expected = mixed(gram, v)
    close(value, expected, 2.e-8)
    return value


class Excess(TestCase):
    def test_full_rank(self):
        for args in [(6, 3, 2, 0), (7, 4, 2, 0), (8, 5, 2, 0)]:
            self.assertGreater(test_form(*args).real, 1.e-7)

    def test_paired_zeros(self):
        for args in [(6, 3, 3, 1), (7, 4, 3, 1), (9, 5, 4, 2)]:
            self.assertGreater(test_form(*args).real, 1.e-7)

    def test_deficient(self):
        close(test_form(6, 4, 2, 0, True))
        close(test_form(6, 4, 3, 1, True))


if __name__ == "__main__":
    main()
