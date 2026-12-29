"""Direct exterior integration for summed_density.md and compact characters."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

alg = run_path(str(Path(__file__).with_name("graded.py")))
Poly, variables, unit = alg["Poly"], alg["variables"], alg["unit"]
S = np.array([[0, 1], [-1, 0]])
G = np.diag([1, 1, -1, -1])
C = np.kron(np.diag([-1, 1]), S)
I = np.eye(4, dtype=int)
D0 = np.kron(np.array([[1, 2], [-2, 1]], dtype=int), np.eye(2, dtype=int))
Ds = [F(1, 5)*D0, 0*I, I, (I+G)//2, (I-G)//2]
eta, L = variables(8, 0)[0][:4], variables(8, 0)[0][4:]


def add(values):
    return sum(values, Poly())


def dot(a, b):
    return add(p*q for p, q in zip(a, b, strict=True))


def mv(M, v):
    return [add(F(a)*p for a, p in zip(r, v, strict=True) if a) for r in M]


def pi(f, size=4):
    for i in range(size):
        f = f.odd(i)
    return f


def action(D, a, u):
    return (F(1, 2)*dot(a, mv(C@(D-I), a))+dot(a, mv(C, u))
            -F(1, 2)*dot(u, mv(C, u)))


def read(i, f):
    return L[i]*f+add(int(t)*f.odd(4+j) for j, t in enumerate(-C[i]) if t)


def transform(u, v, f):
    # Translate exterior letters 4,...,7 and keep independent labels.
    out = Poly()
    for (mask, expo), value in f.items():
        g = Poly({(0, expo): value})
        for i in range(mask.bit_length()):
            if (1 << i) & mask:
                g = g*(v[i-4] if i in range(4, 8) else u[i])
        out = out+g
    return out


class Sum(TestCase):
    def test_integrals(self):
        for D in Ds:
            W = action(D, eta, L).exp(0, 4)
            B = pi(W)
            self.assertEqual(sum(t*t for t in B.values()), 1)
            for k in range(5):
                for ids in combinations(range(4), k):
                    a, b = W, B
                    for i in reversed(ids):
                        a, b = eta[i]*a, read(i, b)
                    self.assertFalse(pi(a)-b)
            rows = [read(i, B) for i in range(4)]
            for x, y in zip(mv(I-D, rows), L):
                self.assertFalse(x-y*B)
            # (11) of summed_bv, including both zero modes.
            for r, q, corr in zip(L, mv(I+D, eta), mv(-C, [B.odd(i+4) for i in range(4)])):
                self.assertFalse(pi((r-q)*W)+2*corr)

    def test_source(self):
        u = variables(12, 0)[0]
        j = u[8:]
        d = mv(C, j)
        for D in Ds:
            S0 = action(D, eta, L)
            lhs = pi((S0+dot(j, eta)).exp(0, 6))
            B = pi(S0.exp(0, 4))
            fac = (dot(j, L)+F(1, 2)*dot(j, mv(C, j))).exp(0, 4)
            shifted = transform(u, [x+y for x, y in zip(L, d)], B)
            self.assertFalse(lhs-fac*shifted)
            nu = np.trace(G@(I-D))
            for (mask, _), val in B.items():
                charge = sum(G[i, i] for i in range(4) if (16 << i) & mask)
                self.assertEqual(charge, -nu)

    def test_marked(self):
        V = np.kron([[2, -1], [1, 0]], np.eye(2, dtype=int))
        for D in Ds:
            w = action(D, eta, L).exp(0, 4)
            B = pi(w)
            dB = pi(F(1, 2)*dot(eta, mv(C@V, eta))*w)
            marked = F(1, 2)*add(int((C@V)[i, j])*read(i, read(j, B))
                                for i in range(4) for j in range(4))
            self.assertFalse(dB-marked)
            self.assertLessEqual(np.sqrt(float(sum(t*t for t in dB.values()))),
                                 np.linalg.norm(V, "nuc")+1.e-11)


if __name__ == "__main__":
    main()
