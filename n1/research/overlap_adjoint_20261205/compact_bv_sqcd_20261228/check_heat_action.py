"""All centered source coefficients, actual Wilson spectrum and heat Ward terms."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm

root = Path(__file__).resolve().parent
heat = run_path(str(root/"heat_overlap.py"))
norms = run_path(str(root/"check_mass_norm.py"))
op = heat["op"]
pf = norms["pf"]


def bcs(A):
    """Coefficients in exp((a^dagger)^T A a^dagger/2) by increasing subsets."""
    for k in range(0, len(A)+1, 2):
        for s in combinations(range(len(A)), k):
            yield sum(1 << i for i in s), pf(A[np.ix_(s, s)])


def quaternionic(rng, J):
    m = rng.normal(size=J.shape)+1j*rng.normal(size=J.shape)
    m += m.conj().T
    return (m+J@m.conj()@J.T)/(2*np.sqrt(len(J)))


def close(x, y, tol=1e-9):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


class Thermal(TestCase):
    def test_all_sources(self):
        rng = np.random.default_rng(521)
        for n in (2, 4):
            plus = set(range(n//2))
            J = np.kron(np.eye(n), np.array([[0, 1], [-1, 0]]))
            chir = np.diag([1]*n+[-1]*n)
            C = -J@chir
            H = quaternionic(rng, J)
            H -= np.eye(2*n)*np.trace(H)/(2*n)
            for u in (0., 0.131, 0.51, 0.92):
                A = heat["from_hermitian"](H, chir, u)
                E = expm(u*H)
                ket = dict(bcs(E@J@E.T))
                fock = dict(norms["coefficients"](n, plus, ket))
                M = block_diag(C@A.D, -C)
                F = np.hstack([np.eye(2*n)]*2)
                for mask, b in fock.items():
                    ids = [j for j in range(2*n) if mask & (1 << j)]
                    k = len(ids)
                    whole = np.block([[M, F[ids].T], [-F[ids], np.zeros((k, k))]])
                    lhs = (-1)**(k*(k-1)//2)*pf(whole)
                    close(lhs, (1j**k)*b*np.exp(-A.log_heavy))
                self.assertEqual(len(fock), 2**(2*n-1))
                print("u", u, "centered words tested", len(fock))

    def test_ward(self):
        rng = np.random.default_rng(92)
        J = np.kron(np.eye(4), np.array([[0, 1], [-1, 0]]))
        G = np.diag([1]*4+[-1]*4)
        C = -J@G
        H = quaternionic(rng, J)
        H -= np.eye(len(H))*np.trace(H)/len(H)
        V = quaternionic(rng, J)
        for u in (0., 0.2, 1.2):
            func = heat["from_hermitian"]
            A = func(H, G, u)
            D, S = A.D, A.sign
            I = np.eye(len(H))
            M = block_diag(C@D, -C)
            q = 1j*np.block([[G@(I-D), G], [G@D, 0*G]])
            E = block_diag(0.5j*C@G@(I-S@S), 0*G)
            close(q.T@M+M@q, E)
            close(np.trace(q), 1j*A.index)
            close(np.trace(np.linalg.solve(M, E))/2, 1j*A.index)
            # (9) also with a nonconstant insertion, by Gaussian differentiation.
            inv = np.linalg.inv(M)
            cov = -inv
            close(q@cov+cov@q.T, -inv@E@inv, 1e-8)
            eps = 2e-5
            d = (func(H+eps*V, G, u).log_heavy-func(H-eps*V, G, u).log_heavy)/(2*eps)
            close(d, 0.5*u*np.trace(S@V))

    def test_lattice(self):
        rng = np.random.default_rng(294)
        shape = (2,)*4
        x = 0.03*rng.normal(size=(16, 4))
        U = (np.cos(x)[..., None, None]*np.eye(2)
             +np.sin(x)[..., None, None]*np.array([[0, -1], [1, 0]]))
        D, delta = op["overlap"](U, shape)
        H = heat["hermitian_wilson"](U, shape)
        ns = len(H)
        for u in (0.12, 0.9, 2.4, 6.):
            A = heat["heat"](U, shape, u)
            err = np.linalg.norm(A.D-D, 2)
            loss = A.log_heavy-0.5*u*np.abs(np.linalg.eigvalsh(H)).sum()
            self.assertLessEqual(err, np.exp(-2*u*delta)+2e-13)
            self.assertGreaterEqual(loss, -1e-11)
            self.assertLessEqual(loss, ns/2*np.exp(-2*u*delta)+1e-11)
            print("two-site sides, u", u, "kernel error", err, "log correction", loss)

    def test_onsite_yukawa(self):
        rng = np.random.default_rng(153)
        for n in (1, 2, 3):
            v = 4*n
            C = op["spin_lift"](op["C"], 1, n)
            for _ in range(6):
                M = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
                M += M.T
                lengths = rng.uniform(size=n)
                d = np.diag(np.tile((1+np.tanh(3*lengths))/2, 4))
                U = np.kron(op["CP"], M)+np.kron(op["CM"], M.conj())
                F = np.hstack([np.eye(v)]*2)
                skew = block_diag(C@d, -C)+F.T@U@F
                heavy = 2*np.logaddexp(3*lengths, -3*lengths).sum()
                expected = heat["log_onsite"](M, lengths)
                close(np.exp(heavy-expected)*pf(skew), 1)


if __name__ == "__main__":
    main()
