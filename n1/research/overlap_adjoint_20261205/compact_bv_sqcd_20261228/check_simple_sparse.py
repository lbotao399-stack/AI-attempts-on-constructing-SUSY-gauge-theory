"""Finite tests for simple_sparse.md. No continuum estimates are assumed."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import unittest


def powerset(words):
    for k in range(1, len(words)+1):
        yield from combinations(words, k)


def numbers():
    for top, eta in product((3, 4, 7, 20, 70), (F(1, 5), F(1, 71), F(1, 1234))):
        delta = min(eta/41, F(1, 202))
        zeta = min(delta/101, eta/(13*(top+3)))
        for b in (0, F(1, 2), 1, 2, F(29, 10), 3, F(7, 2), 4):
            yield top, b, eta, delta, zeta


class TestSparse(unittest.TestCase):
    def test_powers(self):
        count = 0
        for top, b, eta, delta, zeta in numbers():
            self.assertLess(20*delta+3*zeta*(top+3), eta)
            theta = zeta/(2+2*zeta)
            self.assertEqual(1-1/(1+zeta)-theta, theta)
            d = max(0, b-3)
            # Norm gain at Q. The total counts Q^(8 zeta) possible roots
            # in addition to the suppression supplied by (7) and (9).
            self.assertLess(-3*delta-4*delta-d+8*zeta, -5*delta-d)
            # Let Q and M_{s,q} vary independently subject to 1<=M<=Q.
            # Check all vertices for the nonlinear coefficient in (13).
            for decay in (3-delta, F(29, 10)):
                if decay == F(29, 10) and b > 2:
                    continue
                for t in (0, 1):
                    self.assertLessEqual(-5*delta-d+t*(b-decay), -4*delta)
                    self.assertLess(-5*delta-d+t*(b-decay)+8*zeta+delta, 0)
            for a in range(6, 2*top+1):
                w = F(a, 2)
                for exponent in (1+zeta, 1+2*zeta):
                    self.assertLessEqual(exponent*(w-4+8*delta+d), w-4+d+eta)
                    count += 1
        print(count, "endpoint power tests")

    def test_designated_label(self):
        # Input subarray norms t and h on a rooted toy array. Enumerate
        # ordered products of nonempty disjoint sets, with a distinguished
        # label allowed in any position. Dropping disjointness yields (6).
        words = range(6)
        entries = {s: F(7+sum(s), 12000) for s in powerset(words)}
        h = sum(entries.values())
        t = sum(v for s, v in entries.items() if 0 in s)
        p = F(2)
        self.assertLess(p*h, F(1, 4))

        def ordered(rest, k, seen):
            if not k:
                return int(seen)
            return sum(entries[s]*ordered(tuple(i for i in rest if i not in s), k-1,
                                          seen or 0 in s) for s in powerset(rest)
                       if len(rest)-len(s) >= k-1)

        total = 0
        for k in range(2, len(words)+1):
            value = ordered(tuple(words), k, False)
            self.assertGreater(value, 0)
            self.assertLessEqual(value, k*t*h**(k-1))
            total += p**(k-1)*value
        self.assertLess(total, 4*p*h*t)

    def test_roots_and_packing(self):
        # Parent map with R=3 in dimension four. The total counts each
        # child once, while the supremum after a push may count 3**4.
        roots = list(product(range(9), repeat=4))
        parent = Counter(tuple(i//3 for i in x) for x in roots)
        self.assertEqual(max(parent.values()), 3**4)
        self.assertEqual(sum(parent.values()), len(roots))
        for R in (1, 3, 5):
            # Lattice centers separated in the b active directions.
            for b in range(5):
                offsets = list(product(range(-R, R+1), repeat=b))
                self.assertEqual(len(offsets), (2*R+1)**b)
                norm = F(1, R**3)
                self.assertLessEqual(len(offsets)*norm, 3**b*R**max(b-3, 0))
                # Translation of a scaled profile changes how many
                # roots can read a single input.
            support = {(i, j) for i in range(R) for j in range(R)}
            for reach in (0, 1, 3):
                readers = {(i+x, j+y) for i, j in support
                           for x, y in product(range(-reach, reach+1), repeat=2)}
                self.assertEqual(len(readers), (R+2*reach)**2)


if __name__ == "__main__":
    unittest.main()
