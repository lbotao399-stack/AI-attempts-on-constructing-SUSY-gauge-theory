"""Elementary-abelian component extensions of simultaneous_lifts.md.

Compute directly on the regular permutation module. All cochain rows of
the finite vector spaces are represented by bits of nonnegative integers.
"""
from itertools import combinations, product
from unittest import TestCase, main

import numpy as np


def rank(items):
    leading = {}
    for x in items:
        while x:
            i = x.bit_length()
            if i not in leading:
                leading[i] = x
                break
            x ^= leading[i]
    return len(leading)


def solvable(columns, rhs):
    columns = list(columns)
    return rank(columns) == rank([*columns, rhs])


def mul(s, t):
    """F4 with w^2=w+1 and basis 1,w."""
    a, b, c, d = s & 1, s >> 1, t & 1, t >> 1
    return ((a*c) ^ (b*d))+2*((a*d) ^ (b*c) ^ (b*d))


def wedge(x, y):
    return sum(((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k
               for k, (i, j) in enumerate(combinations(range(3), 2)))


def T(d, x, u):
    if d == 3:
        return wedge(x, u)
    return mul(x & 3, u & 3) ^ mul(x >> 2, u >> 2)


def B(d, x, y):
    if d == 3:
        return wedge(x, y)
    s = mul(x & 3, y >> 2) ^ mul(y & 3, x >> 2)
    return mul(s, s)


def lift_by_centers(d, generators):
    axes = tuple(generators)
    pairs = list(combinations(range(len(axes)), 2))
    w = 6-d
    rhs = sum(B(d, axes[i], axes[j]) << (k*w) for k, (i, j) in enumerate(pairs))
    columns = []
    for j, m in product(range(len(axes)), range(d)):
        columns.append(sum(T(d, axes[v if i == j else i], 1 << m) << (k*w)
                           for k, (i, v) in enumerate(pairs) if j in (i, v)))
    return solvable(columns, rhs)


def obstruction(d):
    # Unknowns are coefficients of each C_ij in [x] tensor u_m coordinates.
    # Stack pi C on pairs and the differential on all triples.
    axes = tuple(1 << i for i in range(d))
    pairs = list(combinations(range(d), 2))
    triples = list(combinations(range(d), 3))
    dim = d*2**d
    rhs = sum(B(d, axes[i], axes[j]) << (6*k+d) for k, (i, j) in enumerate(pairs))
    columns = []
    for k, pair in enumerate(pairs):
        for x, m in product(range(2**d), range(d)):
            u = 1 << m
            value = (u | (T(d, x, u) << d)) << (6*k)
            for j, triple in enumerate(triples):
                if all(i in triple for i in pair):
                    direction, = set(triple)-set(pair)
                    row = 6*len(pairs)+dim*j
                    value ^= (u << (row+d*x)) ^ (u << (row+d*(x ^ axes[direction])))
            columns.append(value)
    return rank(columns), rank([*columns, rhs]), len(columns)


class Simultaneous(TestCase):
    def test_two_and_three(self):
        for d in (3, 4):
            n = 2**d
            for a in range(1, n):
                plane = [x for x in range(n) if (x & a).bit_count() % 2 == 0]
                basis = []
                for x in plane:
                    if rank([*basis, x]) > len(basis):
                        basis.append(x)
                self.assertEqual(len(basis), d-1)
                self.assertTrue(lift_by_centers(d, basis))
            self.assertFalse(lift_by_centers(d, [1 << i for i in range(d)]))
            r, r1, cols = obstruction(d)
            self.assertEqual(r1, r+1)
            count = sum(rank(a) == d for a in product(range(n), repeat=4))
            self.assertEqual(count, 2520 if d == 3 else 20160)
            print("dimension", d, "checked hyperplanes", n-1,
                  "regular unknowns", cols, "ranks", r, r1,
                  "excluded", count, "of", n**4)

    def test_algebra(self):
        self.assertEqual(mul(2, 2), 3)
        for d in (3, 4):
            values = range(2**d)
            for x, y, z in product(values, repeat=3):
                self.assertEqual(B(d, x, y), B(d, y, x))
                self.assertEqual(B(d, x, x), 0)
                self.assertEqual(B(d, x, y ^ z), B(d, x, y) ^ B(d, x, z))
                self.assertEqual(T(d, x, y ^ z), T(d, x, y) ^ T(d, x, z))
                self.assertEqual(T(d, x ^ y, z), T(d, x, z) ^ T(d, y, z))
            self.assertEqual(rank(T(d, x, y) for x, y in product(values, repeat=2)), 6-d)

    def test_spin_block(self):
        pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
                 np.diag([1, -1])]
        J = [1j*np.cross(u, np.eye(3)).T for u in np.eye(3)]
        M = sum(np.kron(p, a) for p, a in zip(pauli, J, strict=True))
        np.testing.assert_allclose(np.linalg.eigvalsh(M), [-2, -2, 1, 1, 1, 1], atol=1e-12)
        for scale in (0.01, 0.003):
            links = [np.eye(3)-1j*np.sin(scale)*j+(np.cos(scale)-1)*(j@j) for j in J]
            Y = -np.eye(6, dtype=complex)
            for s, u in zip(pauli, links, strict=True):
                Y += np.kron(np.eye(2), np.eye(3)-(u+u.conj().T)/2)
                Y += np.kron(s, (u-u.conj().T)/2)
            q, _, vh = np.linalg.svd(Y)
            D = (np.eye(6)+q@vh)/2
            self.assertGreater(np.linalg.svd(D, compute_uv=False).min(), 0.49*scale)


if __name__ == "__main__":
    main()
