"""Ghost and link rows on independently marked noncommuting stencils."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

root = Path(__file__).resolve().parent
x = run_path(str(root/"extended_abelian.py"))
gr = run_path(str(root/"graded.py"))
Poly = gr["Poly"]
one = gr["unit"](0)
rng = np.random.default_rng(8846)
rand = lambda *size: rng.integers(-2, 3, size=size)


def transport():
    return expm(.25*sum(float(v)*a for v, a in zip(rand(3), x["op"]["su_generators"](2),
                                                   strict=True)))


def ad(U, X):
    return U@X@U.conj().T


def coeff(z, a):
    return complex(z)*a


def word(v, Z):
    return sum((coeff(b, a) for b, a in zip(v, Z, strict=True)), Poly())


def mword(A, B):
    return [[sum((A[i][k]*B[k][j] for k in range(2)), Poly()) for j in range(2)]
            for i in range(2)]


def expand(mat, factor):
    return [[coeff(mat[i, j], factor) for j in range(2)] for i in range(2)]


def combine(*arr):
    return [[sum((a[i][j] for a in arr), Poly()) for j in range(2)] for i in range(2)]


def neg(arr):
    return [[-v for v in row] for row in arr]


def norm(arr):
    return max((abs(v) for row in arr for p in row for v in p.values()), default=0.)


class Extended(TestCase):
    def test_sc(self):
        # One output color. The local derivatives of Psi and QF are arbitrary
        # odd coefficients. Neighboring slots can carry independent tau.
        gen = gr["variables"](4+4+16+16, 0)[0]
        tau, psi = gen[:4], gen[8:24]
        for _ in range(20):
            z = rand(16)
            T = z@x["lower"]
            V, _ = x["closure"](z)
            F = rand(10, 10)
            F -= F.T.copy()
            d = [[word(rand(16), gen[24:]) for _ in range(16)] for _ in range(4)]
            sF = [[word(rand(40), gen) for _ in range(4)] for _ in range(4)]
            sF = [[sF[i][j]-sF[j][i] for j in range(4)] for i in range(4)]
            sP0 = np.einsum("abij,j,ab->i", x["two"], z, F)/2
            sP = [coeff(sP0[k], one)+sum((tau[i]*d[i][k] for i in range(4)), Poly())
                  for k in range(16)]
            sx = [word(T[k], psi)+word(F[:4, k], tau) for k in range(4, 10)]
            a = word(V[4:], sx)
            for i in range(4):
                a += coeff(V[i], word(T[i], psi))-tau[i]*word(T[i], sP)
                for j in range(4):
                    a -= .5*(coeff(V[i], tau[j])-coeff(V[j], tau[i]))*int(F[i, j])
                    a -= .5*tau[i]*tau[j]*sF[i][j]
            b = sum((-.5*tau[i]*tau[j]*(sF[i][j]-word(T[j], d[i])+word(T[i], d[j]))
                     for i in range(4) for j in range(4)), Poly())
            self.assertEqual(a, b)
            self.assertTrue(b)

    def test_spin_and_link(self):
        a = gr["variables"](6, 0)[0]
        basis = x["op"]["su_generators"](2)
        A = combine(*(expand(t, v) for t, v in zip(basis, a[:3], strict=True)))
        B = combine(*(expand(t, v) for t, v in zip(basis, a[3:], strict=True)))
        U = expand(transport(), one)
        first = combine(mword(A, U), mword(U, B))
        square = combine(neg(mword(A, first)), mword(first, B))
        target = combine(mword(U, mword(B, B)), neg(mword(mword(A, A), U)))
        self.assertLess(norm(combine(square, neg(target))), 1e-12)
        self.assertGreater(norm(target), .01)
        # F with independent values at the two endpoints, also for P_V.
        for _ in range(30):
            z = rand(16)
            T = z@x["lower"]
            V, _ = x["closure"](z)
            F = rand(10, 10)
            F -= F.T.copy()
            q = np.einsum("abij,j,ab->i", x["two"], z, F)/2
            np.testing.assert_array_equal(T@q, -V@F)
            np.testing.assert_array_equal((T@q)[4:]+V[:4]@F[:4, 4:]+V[4:]@F[4:, 4:], 0)

    def test_third_power(self):
        basis = x["op"]["su_generators"](2)
        for _ in range(20):
            C, U, V = (transport() for _ in range(3))
            p, q, r, s = (np.einsum("a,aij->ij", rand(3), basis) for _ in range(4))
            fm, fp, f2 = ad(C.conj().T, p), ad(U, r), ad(U@V, s)
            direct = q-fp+.25*(fp-fm)+.25*ad(U, ad(V, s)-ad(U.conj().T, q))
            target = .25*(f2-3*fp+3*q-fm)
            np.testing.assert_allclose(direct, target, atol=2e-14)


if __name__ == "__main__":
    main()
