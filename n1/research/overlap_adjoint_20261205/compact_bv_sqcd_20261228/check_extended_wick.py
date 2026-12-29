"""Finite identities for extended_wick.md and extended_incidence.md."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

test = run_path(str(Path(__file__).with_name("check_extended_auxiliary.py")))
gr = run_path(str(Path(__file__).with_name("graded.py")))
cl = test["cl"]
rank_lower = test["rank_bound"]
sigma, two = cl["lower"], cl["two"]
U = np.eye(16, dtype=complex)


def wick(M):
    @lru_cache(None)
    def value(word):
        if not word:
            return 1
        return sum(M[word[0], word[i]]*value(word[1:i]+word[i+1:])
                   for i in range(1, len(word)) if M[word[0], word[i]])
    return value


def wick_poly(M, p):
    W = wick(M)
    out = gr["Poly"]()
    for (m, e), val in p.items():
        word = tuple(i for i, n in enumerate(e) for _ in range(n))
        out += (val*W(word))*gr["Poly"]({(m, (0, 0)): 1})
    return out


def stack(*spinors):
    return np.vstack([(z@sigma).T for z in spinors])


class Weighted(TestCase):
    def test_square(self):
        # Direct free symbol check on all ten momenta and ghost pairs,
        # with no assumption on an auxiliary before testing its constraint.
        for i, j in combinations_with_replacement(range(16), 2):
            z = U[i]+U[j]
            v, M = cl["closure"](z)
            T = z@sigma
            self.assertFalse(np.any(T@M))
            r = two@z   # r[A,B] = t^{AB} z
            for axis in range(10):
                eq = M@cl["upper"][axis]
                extra = r[axis].T@T
                self.assertFalse(np.any(eq+v[axis]*U+extra))
                self.assertFalse(np.any((eq+v[axis]*U)@M))
            terms = M@cl["upper"]@r.transpose(0, 2, 1)
            self.assertFalse(np.any(terms))
            for A, B in combinations(range(10), 2):
                mix = M@(cl["upper"][A]@r[B].T+cl["upper"][B]@r[A].T)
                self.assertFalse(np.any(mix))

    def test_contact_derivative(self):
        # Six-factor moments are polynomials of degree at most six in the
        # commuting spinor. Check their derivatives by exact interpolation.
        seen = 0
        for z in (U[1], U[1]+U[2], U[1]+U[2]+U[5]+U[12]):
            h = U[2]+U[3]+1j*U[9]
            M = cl["closure"](z)[1]
            def matrix(t):
                return cl["closure"](z+t*h)[1]
            dM = (matrix(1)-matrix(-1))/2
            W = wick(M)
            samples = {t: wick(matrix(t)) for t in (-3, -2, -1, 1, 2, 3)}
            for word in combinations_with_replacement((1, 2, 3, 5, 9, 12), 6):
                deriv = sum(dM[word[i], word[j]]*W(word[:i]+word[i+1:j]+word[j+1:])
                            for i, j in combinations(range(6), 2))
                measured = sum(w*(samples[t](word)-samples[-t](word))
                               for t, w in ((1, 45), (2, -9), (3, 1)))
                self.assertEqual(60*deriv, measured)
                seen += int(deriv != 0)
            self.assertFalse(np.any((h@sigma)@M+(z@sigma)@dM))
        self.assertGreater(seen, 30)

    def test_full_odd_marks(self):
        # Odd auxiliary antifields, two equations, an odd frame R and
        # independent even nilpotents for theta. Compute the two sides
        # using raw moments and the exponential after pushforward.
        (u, v, t, E, F, p, q, r, s), (x, y) = gr["variables"](9, 2)
        theta = (p*q, r*s)
        for M in (np.array([[2, -1], [-1, 3]]),
                  np.array([[1, -1], [-1, 1]]), np.zeros((2, 2), dtype=int)):
            b = (-theta[0]-v*t, -theta[1]+u*t)
            eq = u*(int(M[0, 0])*E+int(M[0, 1])*F)+v*(int(M[1, 0])*E+int(M[1, 1])*F)
            raw = -theta[0]*x-theta[1]*y+u*t*y-v*t*x+eq
            old = eq+sum((int(M[i, j])*b[i]*b[j] for i in range(2) for j in range(2)),
                         gr["Poly"]())*gr["Fraction"](1, 2)
            self.assertEqual(wick_poly(M, raw.exp(2, 5)), old.exp(2, 5))
            for i, a in enumerate([x, y]):
                mu = int(M[i, 0])*b[0]+int(M[i, 1])*b[1]
                self.assertEqual(wick_poly(M, a*raw.exp(2, 5)), mu*old.exp(2, 5))

    def test_joint_obstructions(self):
        plus = U[[4*j+i for j in range(4) for i in (1, 2)]]
        self.assertEqual(rank_lower(plus), 8)
        v = np.eye(10)[3]-1j*np.eye(10)[2]
        self.assertFalse(np.any(stack(*plus)@v))
        z, a, b = U[1], U[0]+U[5], U[0]+U[9]
        self.assertFalse(np.any(cl["closure"](z)[0]))
        self.assertFalse(np.any((z@sigma)@np.stack([a, b]).T))
        for s in (a, b):
            self.assertEqual(rank_lower(stack(z, s)), 9)
            self.assertFalse(np.any(stack(z, s)@cl["closure"](s)[0]))
        self.assertEqual(rank_lower(stack(z, a, b)), 10)
        self.assertTrue(np.any(np.einsum("a,aij->ij", cl["closure"](a)[0], sigma)@b))

    def test_same_perturbation(self):
        p, b = U[1], U[2]
        # A full seven-dimensional plane at a pure point.
        A = U[[1, 5, 6, 9, 10, 13, 14]].T
        self.assertFalse(np.any(p@sigma@A))
        self.assertEqual(rank_lower(A), 7)
        self.assertEqual(rank_lower(cl["closure"](p)[1]), 1)
        for t in [1, -.5, .25, -.125]:
            e = p+t*b
            B = A-np.outer(b, e@test["S"]@A)/(e@test["S"]@b)
            for z in (e, t*e):
                v, M = cl["closure"](z)
                self.assertTrue(np.any(v))
                self.assertFalse(np.any(z@sigma@B))
                self.assertFalse(np.any(stack(z, *B.T)@v))
                # No inverse of M. Use M sigma(d) = -I on the constrained
                # plane when d.V=1. Here spacetime component 4 suffices.
                self.assertFalse(np.any(M@test["S"]@B+v[3]*B))


if __name__ == "__main__":
    main()
