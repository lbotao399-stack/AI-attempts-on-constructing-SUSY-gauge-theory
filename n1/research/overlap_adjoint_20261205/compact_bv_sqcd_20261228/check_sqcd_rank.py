"""Rank estimate in sqcd_rank.md, including the change of flavor range."""
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm

rng = np.random.default_rng(284)


def mat(n, m):
    return rng.normal(size=(n, m)) + 1j*rng.normal(size=(n, m))


def traceless(A):
    return A-np.trace(A)*np.eye(len(A))/len(A)


def singular(A, j):
    s = np.linalg.svd(A, compute_uv=False)
    return 0 if j >= len(s) else s[j]


def power(r, f):
    return r*(2*f-r)


class Rank(TestCase):
    def test_column(self):
        for n in range(2, 11):
            for t in [1.e-8, .1, 1.]:
                X = traceless(mat(n, n))
                U = expm(t*(X-X.conj().T))
                W = np.eye(n)-U
                self.assertLessEqual(np.linalg.norm(W[:, -1]),
                                     np.linalg.norm(W[:, :-1], axis=0).sum()+1.e-13)
                Z = mat(n, 3*n)
                self.assertLessEqual(singular(Z, n-2)*np.linalg.norm(W, 2),
                                     np.sqrt(n)*np.linalg.norm(W@Z)+1.e-12)

    def test_powers(self):
        for n in range(2, 15):
            for f in range(1, 19):
                r = min(f, n-2)
                vac = f*f if f < n else 2*n*f-n*n+1
                self.assertEqual(vac-power(r, f),
                                 0 if f <= n-2 else 1 if f == n-1 else 4*(f-n)+5)
                for a in range(r+1):
                    k = 2*n*a-a*a
                    m = 2*n*f-k-2*(n-a)*(f-a)
                    self.assertEqual(m, power(a, f))
                    self.assertEqual(m+power(r-a, f-a), power(r, f))

    def test_patch(self):
        for n, f, a in [(3, 1, 1), (4, 2, 1), (5, 5, 2), (7, 11, 4)]:
            r, d = min(f, n-2), n-a
            for rho in [.001, .02, .05]:
                C, F = [rho*mat(d, f-a) for _ in range(2)]
                D = rho**2*mat(d, a)
                H = np.diag(np.linspace(1., 2., a))
                X = mat(a, a)
                K = H+rho**2*(X+X.conj().T)
                Q = block_diag(H, C)
                P = np.block([[K, np.zeros((a, f-a))], [D, F]])
                L = C@C.conj().T - F@F.conj().T
                M = L - D@D.conj().T
                J = H@H-K@K-np.trace(M)*np.eye(a)/d
                Y = D@K
                R = traceless(Q@Q.conj().T-P@P.conj().T)
                self.assertLessEqual(sum(np.linalg.norm(T)**2 for T in
                                         [J, Y, traceless(L)]),
                                     15*np.linalg.norm(R)**2+1.e-14)
                self.assertGreaterEqual(singular(np.hstack((Q, P)), r)+1.e-13,
                                        singular(np.hstack((C, F)), r-a))

    def test_polarised(self):
        for n, f in [(2, 3), (4, 4), (3, 7), (5, 1)]:
            V = 4
            cols, size = [], 1.
            for _ in range(2):
                A = mat(n, f)
                A[0] *= 40.
                A[-1] *= .0001
                B = np.stack([np.zeros_like(A)]+[mat(n, f) for _ in range(V-1)])
                cols.append(A+B)
                size *= np.prod([np.sqrt(V)*singular(A, i)+np.linalg.norm(B)
                                 for i in range(f)])
            Q, P = cols
            c = np.exp(1j*np.arange(V)*2.3)
            value = np.linalg.det(np.einsum("x,xni,xnj->ij", c, P.conj(), Q))
            self.assertLessEqual(abs(value), size)


if __name__ == "__main__":
    main()
