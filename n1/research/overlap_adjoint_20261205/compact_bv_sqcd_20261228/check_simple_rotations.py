"""Finite identities for rotation invariance on separated products."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
import sympy as sp


def spin_character(t, n):
    # n=2j. Fundamental trace t=2cos(angle).
    f, g = 0, 1
    for _ in range(n):
        f, g = g, t*g-f
    return g


class Rotations(TestCase):
    def test_low_spin(self):
        d = run_path(str(Path(__file__).with_name("check_simple_translations.py")))
        _, group = d["lifted_permutations"]()
        self.assertEqual(len(group), 384)
        matrices = np.array([np.array(t).reshape(4, 4) for t in group])
        t = np.trace(matrices[:, :2, :2], axis1=1, axis2=2)
        u = np.trace(matrices[:, 2:, 2:], axis1=1, axis2=2)
        nonzero = []
        for s in range(9):
            for n in range(s+1):
                f = np.mean(spin_character(t, n)*spin_character(u, s-n))
                val = int(np.rint(f.real))
                self.assertLess(abs(val-f), 2e-6)
                if val:
                    nonzero.append((n, s-n, val))
                if s < 8:
                    self.assertEqual(val, int(s == 0))
        self.assertIn((4, 4, 1), nonzero)
        print("Invariants (2j+, 2j-, multiplicity) through total spin 4:", nonzero)

    def test_extremal(self):
        for a in range(19):
            for b in range(a % 2, 19, 2):
                weights = [F((2*j+1)*factorial(a)*factorial(b),
                             factorial((a+b)//2-j)*factorial((a+b)//2+j+1))
                           for j in range(abs(a-b)//2, (a+b)//2+1)]
                self.assertGreater(min(weights), 0)
                self.assertEqual(sum(weights), 1)
        self.assertGreater(4-2+2, 6-F(14, 5))

    def test_null(self):
        metric = sp.diag(0, -1, -1, 0)
        metric[0, 3] = metric[3, 0] = sp.Rational(1, 2)
        null = sp.eye(4)[:, 3]
        gens = []
        for j in [1, 2]:
            y = sp.zeros(4)
            y[j, 0], y[3, j] = 1, 2
            self.assertEqual(y.T*metric+metric*y, sp.zeros(4))
            self.assertEqual(y*null, sp.zeros(4, 1))
            self.assertEqual(y**3, sp.zeros(4))
            gens.append(y)
        basis = [sp.eye(4)[:, j] for j in range(4)]
        tensors = [a*b.T+b*a.T for a, b in combinations_with_replacement(basis, 2)]
        def image(t):
            return sp.Matrix.vstack(*[(y*t+t*y.T).reshape(16, 1) for y in gens])
        invariant = sp.Matrix.hstack(*(image(t) for t in tensors))
        divergence = sp.Matrix.hstack(*(t*metric*null for t in tensors))
        self.assertEqual(invariant.rank(), 8)
        self.assertEqual(sp.Matrix.vstack(invariant, divergence).rank(), 9)
        self.assertTrue(image(metric.inv()).is_zero_matrix)
        self.assertTrue(image(null*null.T).is_zero_matrix)
        self.assertTrue((null*null.T*metric*null).is_zero_matrix)

    def test_divergence(self):
        x = sp.Matrix(sp.symbols("x0:4"))
        f = x.dot(x)**2
        df = sp.Matrix([f.diff(y) for y in x])
        v = sp.Matrix(sp.symbols("v0:4"))
        p = sp.symbols("p")
        # Independent jet variables p, v and symmetric Hessian at x.
        h = sp.Matrix(4, 4, sp.symbols("h0:16"))
        h = h+h.T
        def deriv(j, term):
            return term.diff(x[j])+term.diff(p)*v[j]+sum(
                term.diff(v[l])*h[l, j] for l in range(4))
        for i in range(4):
            for j in range(i):
                a = x[i]*df.dot(v)-df[i]*p
                b = x[j]*df.dot(v)-df[j]*p
                flux = x[i]*df.dot(h[:, j])-x[j]*df.dot(h[:, i])
                self.assertEqual(sp.expand(deriv(j, a)-deriv(i, b)-flux), 0)


if __name__ == "__main__":
    main()
