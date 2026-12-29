"""Finite linear algebra of kernel_products.md. No PDE solver is used."""
from math import factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
import sympy as sp
from scipy.linalg import block_diag

op = run_path(str(Path(__file__).with_name("overlap.py")))
s1, s2, s3 = op["_pauli"]
spins = [np.eye(2), s1, s2, s3]


def close(a, b=0.):
    np.testing.assert_allclose(a, b, atol=1.e-10, rtol=1.e-10)


def action(A, B):
    return np.kron(A, np.eye(B.shape[0]))+np.kron(np.eye(A.shape[0]), B)


def row_span(rows, gens):
    basis = []

    def add(y):
        # Two passes remove near-zero directions in this finite test.
        v = y.ravel().astype(complex)
        for _ in range(2):
            for b in basis:
                v -= (b.conj()@v)*b
        n = np.linalg.norm(v)
        if n > 1.e-9:
            basis.append(v/n)

    for row in rows:
        add(row)
    i = 0
    while i < len(basis):
        for M in gens:
            add(basis[i]@M)
        i += 1
    return np.array(basis)


class ProductTest(TestCase):
    def test_equal_casimir(self):
        # Fundamental and dual of SU(3). The summed square is scalar.
        f = op["su_generators"](3)
        ident = np.eye(3)
        reps = [block_diag(T, T.conj()) for T in f]
        close(sum(T@T for T in reps), -4/3*np.eye(6))
        # A single torus generator has disjoint weight sets on the two.
        t = np.diag([1., 1., -2.])
        h = block_diag(t, -t)
        # p(z)=1 for z=1,-2 and p(z)=0 for z=-1,2.
        p = np.eye(6)/2+3*h/4-np.linalg.matrix_power(h, 3)/4
        close(p, block_diag(ident, 0.*ident))
        # Compute cyclic row spans under the original infinitesimal
        # generators. Include just one component of the color trace.
        G = [action(np.kron(A, T), np.kron(A, T.conj())) for A in spins for T in f]
        row = np.kron(1j*s2, ident)
        self.assertEqual(len(row_span([row], G)), 36)

    def test_two_adjoint(self):
        # The three-dimensional real adjoint and its bracket.
        T = np.array([[[0., 0., 0.], [0., 0., -1.], [0., 1., 0.]],
                      [[0., 0., 1.], [0., 0., 0.], [-1., 0., 0.]],
                      [[0., -1., 0.], [1., 0., 0.], [0., 0., 0.]]])
        G = [action(np.kron(A, t), np.kron(A, t)) for A in spins for t in T]
        sym = np.kron(1j*s2, T[0])
        alt = np.kron(1j*s2, np.eye(3))
        for row, sign, size in [(sym, 1, 21), (alt, -1, 15)]:
            B = row_span([row], G).reshape(-1, 6, 6)
            self.assertEqual(len(B), size)
            close(B.transpose(0, 2, 1), sign*B)
        self.assertEqual(len(row_span([sym+alt], G)), 36)

    def test_radial_jets(self):
        x, y, r = sp.symbols("x y r")
        # Hold the source fixed while differentiating the first term.
        for m in range(1, 19):
            g = lambda a, b: (a-b)**(-3)
            F = lambda a, b: (a-b)**m
            left = sp.diff(g(x, y)*F(y, 0), x, m-1)
            right = sp.diff(g(0, y)*F(x, y), x, m-1)
            scale = r**2/factorial(m)
            self.assertEqual(sp.simplify(scale*left.subs({x: 0, y: -r})), -sp.Rational(m+1, 2))
            self.assertEqual(sp.simplify(scale*right.subs({x: 0, y: -r})), 1)

    def test_spin_equalizer(self):
        D = op["GAMMA"]
        rng = np.random.default_rng(526)
        for n in [*np.eye(4), *rng.normal(size=(4, 4))]:
            gamma = sum(c*a for c, a in zip(n/np.linalg.norm(n), D))
            for s in [slice(0, 2), slice(2, 4)]:
                matrices = [(gamma@a)[s, s] for a in D]
                self.assertEqual(np.linalg.matrix_rank(np.array(matrices).reshape(4, 4)), 4)
                diff = np.vstack([action(a, -a) for a in matrices])
                self.assertEqual(np.linalg.matrix_rank(diff), 4)
                # The opposite sign admits a spin singlet for traceless generators.
                plus = np.vstack([action(a, a) for a in spins[1:]])
                self.assertEqual(np.linalg.matrix_rank(plus), 3)


if __name__ == "__main__":
    main()
