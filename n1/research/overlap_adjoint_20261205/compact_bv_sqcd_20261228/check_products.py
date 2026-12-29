"""Finite cubical, quotient-Haar and charge checks for products.md."""

from collections import Counter
from itertools import combinations, product
from fractions import Fraction
import unittest

import numpy as np
import sympy as sp


def shift(x, m):
    return tuple((v + int(i == m)) % 2 for i, v in enumerate(x))


def cell(k):
    return [(x, f) for x in product(range(2), repeat=4)
            for f in combinations(range(4), k)]


def coboundary(k):
    pos = dict(zip(cell(k), range(len(cell(k)))))
    rows = []
    for x, p in cell(k + 1):
        row = 0
        for i, m in enumerate(p):
            f = p[:i] + p[i+1:]
            row ^= (1 << pos[x, f]) ^ (1 << pos[shift(x, m), f])
        rows.append(row)
    return rows


def rank2(rows):
    pivot = {}
    for v in rows:
        while v:
            j = v.bit_length() - 1
            if j not in pivot:
                pivot[j] = v
                break
            v ^= pivot[j]
    return len(pivot)


def times2(row, vector):
    return (row & vector).bit_count() % 2


class Products(unittest.TestCase):
    def test_cubical_flux(self):
        d0, d1, d2 = [coboundary(k) for k in range(3)]
        self.assertEqual([rank2(q) for q in (d0, d1, d2)], [15, 45, 45])
        for a, b in ((d0, d1), (d1, d2)):
            for row in b:
                total = 0
                for i, r in enumerate(a):
                    if row & (1 << i):
                        total ^= r
                self.assertEqual(total, 0)
        planes = list(combinations(range(4), 2))
        reps = [sum(1 << i for i, (x, p) in enumerate(cell(2))
                    if p == (m, n) and x[m] == x[n] == 1) for m, n in planes]
        periods = [sum(1 << i for i, (x, p) in enumerate(cell(2))
                       if p == q and sum(x) == sum(x[j] for j in q)) for q in planes]
        self.assertEqual(rank2(d2 + periods), 51)
        for coeff in product(range(2), repeat=6):
            v = sum(c*r for c, r in zip(coeff, reps))
            self.assertFalse(any(times2(row, v) for row in d2))
            self.assertEqual(tuple(times2(row, v) for row in periods), coeff)
        # Adjoin a single plaquette of unclosed sign. It fails exactly four cubes.
        self.assertEqual(sum(times2(row, 1) for row in d2), 4)

    def test_periodized_haar(self):
        # Exact finite-group analogue on the 2x2 two-torus, Z/4 -> Z/2.
        # In two dimensions all 2-cochains are closed. Compare a mixed insertion
        # with each sector, including the image-size factor 2^(4-1).
        weight = [11, 3, 2, 3]

        def faces(edges, order):
            return [(edges[2*i] + edges[2*(i ^ 1)+1] - edges[2*(i ^ 2)]
                     - edges[2*i+1]) % order for i in range(4)]

        stats = Counter()
        for edges in product(range(4), repeat=8):
            p = faces(edges, 4)
            link = (-1)**(edges[0] + edges[2])
            for b in (0, 1):
                read = [(p[0]+2*b) % 4, *p[1:]]
                value = 1
                for u in read:
                    value *= weight[u]
                stats[b, 0] += value
                stats[b, 1] += value * link
                stats[b, 2] += value * (-1)**p[1]
        other = Counter()
        for edges in product(range(2), repeat=8):
            p = faces(edges, 2)
            value = 1
            for u in p:
                value *= weight[u] + weight[u+2]
            other[0] += value
            other[1] += value * (-1)**(edges[0]+edges[2])
            other[2] += value * (-1)**p[1]
        for i in range(3):
            self.assertEqual(Fraction(other[i], 2**8),
                             8*Fraction(stats[0, i] + stats[1, i], 4**8))
        self.assertNotEqual(stats[0, 0], stats[1, 0])
        self.assertNotEqual(stats[0, 2]*stats[1, 0], stats[1, 2]*stats[0, 0])

    def test_toric_shift_and_doublet_twist(self):
        # Twisted flat SO(3) links, period 1/2 in U(1), six choices of plane.
        # Uniform central plaquette 1/(2 N^2) is in the cap for large N.
        n = 32
        one = np.eye(2)
        a = np.array([[0, 1j], [1j, 0]])
        b = np.diag([1j, -1j])
        for m, k in combinations(range(4), 2):
            def edge(x, i):
                mat = a if i == m else b if i == k else one
                angle = (x[m] if i == k else -n*x[k] if i == m and x[m] == n-1 else 0)
                return mat if x[i] == n-1 else one, angle

            def step(x, i):
                y = x.copy()
                y[i] = (x[i]+1) % n
                return y

            periods = 0
            for i, j in product(range(n), repeat=2):
                x = [0]*4
                x[m], x[k] = i, j
                u, v, s, t = edge(x, m), edge(step(x, m), k), edge(step(x, k), m), edge(x, k)
                sign = int(i == j == n-1)
                mat = u[0] @ v[0] @ s[0].conj().T @ t[0].conj().T
                np.testing.assert_array_equal(mat, (-1)**sign * one)
                corrected = u[1] + v[1] - s[1] - t[1] + n*n*sign
                self.assertEqual(corrected, 1)
                periods += corrected
            self.assertEqual(Fraction(periods, 2*n*n), Fraction(1, 2))
            self.assertLess(240**2*(1-np.cos(np.pi/n**2)), 1)

    def test_graded_charge_sum(self):
        f, p = sp.Matrix([[0, 1], [0, 0]]), sp.diag(1, -1)
        tensor = sp.kronecker_product
        r = [tensor(f, sp.eye(2)), tensor(p, f)]
        # Independent factors with a=1,2, H=(5,3), P_3=(3,-3).
        # The second factor saturates the light cone.
        u = [sp.sqrt(v)*q for v, q in zip([8, 2], r)]
        v = [sp.sqrt(w)*q for w, q in zip([0, 12], r)]
        def total(odd_sign):
            return [tensor(x, sp.eye(4)) + tensor(odd_sign, y)/sp.sqrt(2)
                    for x, y in zip(u, v)]
        q = total(tensor(p, p))
        for i, j in product(range(2), repeat=2):
            self.assertEqual(q[i]*q[j] + q[j]*q[i], sp.zeros(16))
            self.assertEqual(q[i]*q[j].H + q[j].H*q[i], 8*int(i == j)*sp.eye(16))
        wrong = total(sp.eye(4))
        self.assertFalse((wrong[1]*wrong[1]).is_zero_matrix)


if __name__ == "__main__":
    unittest.main(verbosity=2)
