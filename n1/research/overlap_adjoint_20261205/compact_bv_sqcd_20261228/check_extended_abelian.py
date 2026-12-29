"""Clifford and Fierz tensors, all ghost quadratics and two subsectors."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

x = run_path(str(Path(__file__).with_name("extended_abelian.py")))
lower, upper, tilde, t, metric, inverse = (x[j] for j in (
    "lower", "upper", "tilde", "two", "metric", "inverse"))
C, G, P, S, gamma = (x[j] for j in ("C", "G", "P", "S", "gamma"))
equal = np.testing.assert_array_equal


def polar(n):
    I = np.eye(n)
    yield from I
    for i, j in combinations(range(n), 2):
        yield I[i]+I[j]


class Clifford(TestCase):
    def test_clifford(self):
        # Inputs in the Clifford and Fierz arrays are Gaussian integers.
        for a in (lower, upper, tilde):
            equal(a, np.round(a))
            self.assertLessEqual(np.max(abs(a)), 2)
            equal(a, a.swapaxes(1, 2))
        equal(metric@inverse, np.eye(10))
        L = tilde[:, None]@lower[None, :]
        equal(L+L.swapaxes(0, 1), (2*inverse)[:, :, None, None]*np.eye(16))
        equal(np.trace(L, axis1=2, axis2=3), 16*inverse)
        D = np.einsum("aij,akl->ijkl", lower, upper)
        equal(D+D.transpose(0, 2, 1, 3)+D.transpose(0, 2, 3, 1), 0)
        print("exact Clifford entries", L.size, "Fierz entries", D.size)

    def test_all_quadratics(self):
        count = 0
        for z in polar(16):
            T, R, v = x["symbols"](z)
            M, a = x["hessian"](z)
            V, Hess = x["closure"](z)
            equal(T, z@lower)
            equal(M, Hess)
            equal(v, V[:4])
            equal(a, V)
            equal(R, (t[:4]@z).swapaxes(1, 2))
            equal(T@M, 0)
            equal(V@T, 0)
            equal(M, M.T)
            equal(V@inverse@V, 0)
            equal((t@z).swapaxes(1, 2)@T, -V[:, None, None]*np.eye(16)-M@upper)
            target = np.eye(10)[:, :, None]*V[None, None, :]
            equal(np.einsum("ai,bci->abc", T, t@z), target-target.swapaxes(1, 2))
            count += 1
        print("quadratic ghost coefficients by polarization", count)

    def test_one_ghost(self):
        for z in polar(4):
            v, M = x["closure"](np.r_[z, np.zeros(12)])
            equal(v[4:], 0)
            h = G@z
            B = np.outer(P[0]@z, P[1]@z)
            matter = -2*(B+B.T)
            equal(M, block_diag(np.outer(h, h), matter, matter, matter))
        u = np.zeros(16)
        u[0], u[5] = 1, 1
        v, _ = x["closure"](u)
        equal(v[:4], 0)
        self.assertGreater(np.max(abs(v[4:])), 0)

    def test_two_ghosts(self):
        # The vector and X01 (conjugate X23) are closed with spinors 0 and 1.
        kept = [0, 1, 2, 3, 4, 9]
        gone = [5, 6, 7, 8]
        for z in polar(8):
            full = np.r_[z, np.zeros(8)]
            T, R, _ = x["symbols"](full)
            v, M = x["closure"](full)
            equal(T[kept, 8:], 0)
            equal(T[gone, :8], 0)
            equal(R[:, :8, gone], 0)
            equal(R[:, 8:, kept], 0)
            equal(v[gone], 0)
            equal(M[:8, 8:], 0)

    def test_reflection_and_invariance(self):
        parity = [1, 1, 1, -1]
        rb = block_diag(np.diag(parity), x["star"])
        rf = np.kron(np.eye(4), S)
        for z in np.eye(16):
            T, R, _ = x["symbols"](z)
            Tbar, Rbar, _ = x["symbols"](rf@z)
            equal(rb@T, -Tbar.conj()@rf)
            for mu in range(4):
                equal(rf@R[mu], parity[mu]*Rbar[mu].conj()@rb)
            for k in polar(4):
                r = np.einsum("a,aib->ib", k, R)
                p = np.einsum("a,aij->ij", k, x["spin"])
                equal(x["boson_metric"](k)@T, r.T@p)

    def test_rank_examples(self):
        z = np.eye(16)
        for a, ranks in ((z[0], (5, 1)), (z[0]+z[5], (9, 7)),
                         (z[0]+z[3], (9, 7)), (z[2]+1j*z[7], (9, 7)),
                         (z[1]+z[4]+1j*z[8]+1j*z[13], (9, 7))):
            T = a@lower
            _, M = x["closure"](a)
            self.assertEqual((np.linalg.matrix_rank(T), np.linalg.matrix_rank(M)), ranks)


if __name__ == "__main__":
    main()
