"""Finite tests of the central two-form blocking map."""
from itertools import product
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np


a = run_path(str(Path(__file__).with_name("flux_cochains.py")))
d, P, T = a["differential"], a["replicate"], a["coarse"]
axis_list = a["AXES"]
correct = a["tree_correction"]
same = np.testing.assert_array_equal


def tree_potential(links, L, order):
    """Sum the link relifting along the tree to each fine vertex."""
    n = links.shape[1]
    out = np.zeros((1,)+(n,)*4, dtype=np.int64)
    for target in product(range(n), repeat=4):
        pos = [(i+L//2)//L*L for i in target]
        for j in order:
            while pos[j] != target[j]:
                sign = 1 if pos[j] < target[j] else -1
                lower = pos.copy()
                lower[j] += min(sign, 0)
                out[(0,)+target] += sign*links[(j,)+tuple(i % n for i in lower)]
                pos[j] += sign
    return out


class TestBlocks(unittest.TestCase):
    def test_subdivision(self):
        rng = np.random.default_rng(568)
        for modulus in (2, 3, 4, 6):
            for k, count in enumerate((1, 4, 6, 4)):
                A = rng.integers(modulus, size=(count, 2, 2, 2, 2))
                B = P(A, k, 3, modulus)
                same(T(B, k, 3, modulus), A)
                same(P(d(A, k, modulus), k+1, 3, modulus), d(B, k, modulus))
                F = rng.integers(modulus, size=B.shape)
                same(d(T(F, k, 3, modulus), k, modulus), T(d(F, k, modulus), k+1, 3, modulus))

    def test_repair(self):
        rng = np.random.default_rng(41)
        for n, m, order in [(6, 2, axis_list), (9, 3, (3, 1, 0, 2)), (6, 6, (1, 0, 3, 2))]:
            L = 3
            flux = (1, 1, 1, 1, 1, 1)  # Pf=1 modulo m
            B = a["wall"](n, flux, m)
            U = rng.integers(m, size=(4,)+(n,)*4)
            B = (B+d(U, 1, m)) % m
            same(d(B, 2, m), 0)
            C = T(B, 2, L, m)
            self.assertEqual(a["periods"](C, m), flux)
            same(d(C, 2, m), 0)
            c = correct(B, L, m, order)
            same(d(c, 1, m), (B-P(C, 2, L, m)) % m)
            same(T(c, 1, L, m), 0)
            same(tree_potential(c, L, order), 0)
            # Arbitrary relifting, including links crossing the seams.
            relift = rng.integers(m, size=U.shape)
            change = (B-d(relift, 1, m)) % m
            cp = correct(change, L, m, order)
            frame = tree_potential(relift, L, order)
            face = P(T(relift, 1, L, m), 1, L, m)
            same(cp, (c-relift+d(frame, 0, m)+face) % m)
            self.assertEqual(a["periods"](change, m), flux)
            self.assertTrue(np.any(P(C, 2, L, m)))
            # A single defect face fails closure. It cannot be repaired
            # by replacing the six plane products.
            B[0, 0, 0, 0, 0] += 1
            with self.assertRaises(ValueError):
                correct(B, L, m, order)
            print(n**4, "sites,", m, "central units, order", order)


if __name__ == "__main__":
    unittest.main()
