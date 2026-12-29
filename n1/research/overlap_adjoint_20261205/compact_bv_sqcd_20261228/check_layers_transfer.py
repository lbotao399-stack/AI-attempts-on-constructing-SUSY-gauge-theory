"""Check the sign criterion before averaging, including complex flavor mixing."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, null_space

root = Path(__file__).resolve().parent
row = run_path(str(root/"check_layers_positive.py"))
G, C, J, g, V, lay, close, op = (row[a] for a in ("G", "C", "J", "g", "V", "lay", "close", "op"))
hot = run_path(str(root/"check_heat_transfer.py"))
R = g@G


def criterion(rng, masses, m):
    # One shared layer list with non-diagonal positive spatial Wilson term.
    n = len(masses)
    steps = rng.uniform(.04, .77, m)
    T = rng.normal(size=(n, n))
    W = T@T.T
    # Add a tangential skew derivative. This contributes only pure terms.
    T = T-T.T
    H = np.kron(G, W)+np.kron(G@op["GAMMA"][1], T)
    j, chir, c = (np.kron(z, np.eye(n)) for z in (J, G, C))
    A = lay["local_kinetic"](H, j, chir, steps)
    M = np.kron(op["CP"], masses)+np.kron(op["CM"], masses.conjugate())
    A[:8*n, :8*n] += np.tile(M, (2, 2))
    D = A[:8*n, 8*n:]
    fields = A[8*n:, 8*n:]+D.T@np.linalg.solve(A[:8*n, :8*n], D)
    # Variables ordered as in layers_transfer.md. Independent incoming b,bar,
    # then their reflections, without the difference across neighboring rows.
    v = np.kron(V, np.eye(n))
    zero = 0*v
    left = np.block([[zero, v], [v, zero]])
    right = left@lay["reflection"](chir, c, np.kron(g, np.eye(n)), 1)[8*n:, 8*n:]
    L = np.kron(np.eye(m), left)
    Y = np.kron(np.eye(m), right)
    close(L@L.T, np.eye(len(L)))
    close(L@Y.T, 0)
    mixed = L@fields@Y.T
    close(mixed, mixed.T.conj())
    zs = np.hstack((v@j@v.T, np.eye(2*n), np.zeros((2*n, 4*n*(m-1)))))
    U = (np.linalg.solve(np.eye(n)+masses, np.eye(n)-masses)).real
    diff = np.eye(m)+np.diag(np.ones(m-1), 1)
    B = np.kron(2*diff.T@np.diag(steps)@diff, np.kron(np.eye(4), W))
    close(mixed, B+2*zs.T@np.kron(np.eye(2), U)@zs)
    # Constrain z -> d by a right inverse plus the kernel of z.
    F = zs.T/2
    N = null_space(zs)
    Q = F.T@mixed@N
    actual = F.T@mixed@F-Q@np.linalg.solve(N.T@mixed@N, Q.T.conj())
    reduced = W/np.sum(1/steps)+2*U
    close(actual, np.kron(np.eye(2), reduced), 4e-8)
    return int(np.min(np.linalg.eigvalsh(reduced)) < -1e-7)


class OneStep(TestCase):
    def test_multiple(self):
        rng = np.random.default_rng(8648)
        trials = failures = 0
        for n in (1, 2, 4):
            for m in (1, 2, 4):
                for _ in range(6):
                    M = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
                    M = (M+M.T)*.58
                    failures += criterion(rng, M, m)
                    cap = M/np.sqrt(1+np.linalg.norm(M)**2)
                    self.assertEqual(criterion(rng, cap, m), 0)
                    trials += 1
        self.assertGreater(failures, 5)
        print("mixed-form comparisons", 2*trials, "indefinite uncapped", failures)

    def test_spectrum(self):
        count = 0
        for M in (.1+.9j, .1-1.2j, 1., 2., 2.1j, -2., .37):
            for steps in ([.05], [.4], [.08, .21]):
                threshold = 3/np.sum(1/np.array(steps))+2*((1-M)/(1+M)).real
                R0 = row["row"](steps, M)
                eig = np.linalg.eigvalsh(R0)
                self.assertEqual(bool(threshold < 0), bool(eig[0] < -1e-9))
                if threshold < 0:
                    even = [k for k in range(len(R0)) if k.bit_count() % 2 == 0]
                    self.assertLess(np.linalg.eigvalsh(R0[np.ix_(even, even)])[0], -1e-10)
                    count += 1
        self.assertGreater(count, 2)
        print("negative even-sector row spectra", count, "of 21")

    def test_heat_limit(self):
        # Replace the prefactor u by scaling E,F and take vanishing
        # interior evolution in the same one-site spin basis.
        E, F = (hot[a][0]/np.sqrt(hot["u"]) for a in ("E", "F"))
        close(E@F+F@E, 0)
        for M in (0., .38, 1., 2., 5.):
            val = hot["bra"](M)@E@F@hot["bottom"]
            close(val, (1-M**2)/2)
        x, w = np.polynomial.legendre.leggauss(12)
        res = 0.
        for s, p in zip((1+x)/2, w/2, strict=True):
            for t, q in zip((1+x)/2, w/2, strict=True):
                res += p*q*hot["kernel"]([(s, 0)], [(t, 0)], 2.).real
        self.assertLess(res, -.01)
        print("constant one-event wave at u =", hot["u"], "weight", res)


if __name__ == "__main__":
    main()
