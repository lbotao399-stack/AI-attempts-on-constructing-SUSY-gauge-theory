"""Finite linear, order and power checks for simple_contacts.md."""
from itertools import combinations
from math import factorial
from unittest import TestCase, main

import numpy as np
import sympy as sp


def normal(A, m, n):
    D = sum((sp.eye(n)[j, :] for j in A), sp.zeros(1, n))
    total = sum(m[j] for j in A)
    return [sp.eye(n)[j, :]-sp.Rational(m[j], total)*D for j in A[:-1]]


def combine(part, m, n):
    b = [v for a in part for v in normal(a, m, n)]
    # Collapse these blocks at their true weighted centers.
    M = [sum(m[j] for j in a) for a in part]
    rows = [sum((sp.eye(n)[j, :] for j in a), sp.zeros(1, n)) for a in part]
    D = sum(rows, sp.zeros(1, n))
    b.extend(r-sp.Rational(mm, sum(M))*D for mm, r in zip(M[:-1], rows[:-1]))
    b.append(D)
    return sp.Matrix.vstack(*b)


class Contacts(TestCase):
    def test_basis(self):
        count = 0
        for n in range(2, 8):
            m = [(j+1)**2 for j in range(n)]
            single = combine([list(range(n))], m, n)
            self.assertEqual(single.det(), 1)
            inv = single.inv()
            for k in range(n-1):
                for split in combinations(range(1, n), k+1):
                    cuts = (0, *split, n)
                    p = [list(range(i, j)) for i, j in zip(cuts, cuts[1:])]
                    a = combine(p, m, n)
                    self.assertEqual(abs(a.det()), 1)
                    self.assertEqual((a*inv)[:, -1], sp.eye(n)[:, -1])
                    count += 1
        self.assertNotEqual(combine([[0, 1], [2]], [1, 1, 2], 3),
                            combine([[0, 1], [2]], [1, 1, 1], 3))
        print(count, "nontrivial weighted partitions with the same tangent derivative")

    def test_detection(self):
        # Coefficient basis u^b/b! after restriction at u=0.
        u, v = sp.symbols("u v")
        idx = [(i, j) for i in range(6) for j in range(6-i)]
        P = sp.Matrix([[sp.diff(u**i*v**j/(factorial(i)*factorial(j)), u, a, v, b)
                        .subs({u: 0, v: 0}) for a, b in idx] for i, j in idx])
        self.assertEqual(P, sp.eye(len(idx)))
        # Detection with no bound on the preexisting null coefficient.
        for n in (4, 20, 60, 120):
            u = sp.Matrix([[1, 0], [1, 1]])
            data = sp.Matrix([2, -3])
            null = sp.Matrix([0, 2**n, 0])
            column = sp.Matrix([2, 0, -3])+null
            detect = u*sp.Matrix([[1, 0, 0], [0, 0, 1]])
            self.assertEqual(u.inv()*detect*column, data)
            self.assertEqual(u.inv()*detect*null, sp.zeros(2, 1))

    def test_powers(self):
        # Summed linear remainder and ordered inverse.
        for b in range(-6, 31):
            for N, s, j in ((31, 12, 3), (20, 11, 10), (20, 20, 1)):
                self.assertEqual((b-4)*N+(3-b)*(N-s), (b-4)*s-(N-s))
                self.assertEqual((b-4)*(s-j)+(3-b)*(N-j), (3-b)*(N-s)-(s-j))
        levels = np.cumsum(np.r_[0, np.log([3, 9, 3, 27, 3, 3]*200)])
        for alpha in (0.05, 0.7, 0.9, 0.99):
            # Remove total M^(-alpha) from the sum of numerical remainders.
            gain = np.exp(-(1-alpha)*(levels-levels[0]))
            self.assertLessEqual(sum(gain), 1/(1-3**(alpha-1))+1e-10)
            self.assertGreater(sum(np.ones_like(gain)), 1000)

    def test_order_budget(self):
        for d in ((3, 4, 7, 11), (3, 3, 3, 3, 3, 3), (4, 4, 4), (4.5, 5.5, 3.5)):
            for j in range(1, len(d)):
                left = 4+sum(w-4 for w in d[:j])
                right = 4+sum(w-4 for w in d[j:])
                self.assertEqual(left+right-4, 4+sum(w-4 for w in d))


if __name__ == "__main__":
    main()
