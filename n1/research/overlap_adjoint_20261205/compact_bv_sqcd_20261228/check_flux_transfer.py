"""Finite algebra checks for flux_transfer.md. No analytic inputs certified."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor, log
import unittest

pairs = list(combinations(range(4), 2))


def crossing(mask, axis):
    return {i for i in mask if axis in pairs[i]}


class TestTransfer(unittest.TestCase):
    def test_cuts(self):
        for bits in product((0, 1), repeat=6):
            flux = {i for i, bit in enumerate(bits) if bit}
            stack = [(flux, ())]
            while stack:
                mask, axes = stack.pop()
                if not mask:
                    self.assertLessEqual(len(axes), 3)
                    # Each time one cuts, the original and its prior
                    # copies still lie on the positive side of that axis.
                    copies = {(1, 1, 1, 1)}
                    for j in axes:
                        self.assertTrue(all(x[j] == 1 for x in copies))
                        copies.update({tuple(-v if a == j else v for a, v in enumerate(x))
                                       for x in copies})
                    self.assertEqual(len(copies), 2**len(axes))
                    continue
                for j in range(4):
                    hit = crossing(mask, j)
                    if hit:
                        self.assertNotIn(j, axes)
                        stack.append((mask-hit, axes+(j,)))

    def test_chiral_difference(self):
        # Individual ranks can fail to have the residue of the
        # untwisted bra; two changes on the same class are neutral.
        cases = 0
        for h in range(2, 36):
            m = 2*h
            for a in range(h):
                residues = {(-m*(k-F(a, h))) % m for k in range(-7, 8)}
                self.assertEqual(residues, {2*a})
                r = [m*k+2*a for k in range(-3, 4)]
                self.assertTrue(all((x-y) % m == 0 for x, y in combinations(r, 2)))
                if a:
                    self.assertTrue(all(x % m != 0 for x in r))
                cases += 1
        print(cases, "rank-residue cases")

    def test_cutoff_exponents(self):
        # The winding suppression has exponent strictly greater than
        # the depth power needed for the fixed-level comparison.
        self.assertEqual(2*F(19, 20)*F(2, 3), F(19, 15))
        for t in list(range(64, 2400)) + [10**k for k in range(4, 200)]:
            # ceil(2 log_3 t), computed without a rounding error
            s = floor(2*log(t)/log(3))
            if 3**s < t*t:
                s += 1
            self.assertTrue(3**(s-1) < t*t <= 3**s)
            self.assertLess(s, t-1)
        # Powers of logarithms are not asserted small at moderate t.
        for j in range(1, 22):
            t = 3**(50*j)
            s = ceil(2*log(t)/log(3))
            self.assertLess((1+s)**3, F(t, 1000))
            self.assertGreater((t*t)**19, (t+(1+s)**3)**30)


if __name__ == "__main__":
    unittest.main()
