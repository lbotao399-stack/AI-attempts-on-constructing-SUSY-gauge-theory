"""Exact finite checks of the weights, volume and two-column loss accounting."""
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest


def rooted(rate, length):
    # rate represents exp(a), so positive integral radii need no floating arithmetic.
    return (1+length)*rate**length


class Histories(unittest.TestCase):
    def test_two_windings(self):
        # At n = 10 and exp(a) = 13/10 the single window holds, the double one fails.
        n, rate = 10, F(13, 10)
        self.assertGreaterEqual(rooted(rate, n), n*n)
        self.assertLess(rooted(rate, 2*n), n**4)
        for n, rate in product((1, 5, 10, 20, 32, 42), (F(1), F(7, 6), F(5, 4), F(2))):
            a, b = rooted(rate, n), rooted(rate, 2*n)
            self.assertGreaterEqual(a*a, b)
            self.assertFalse(b >= n**4 and a < n**2)
            w = max(F(1, n**4), 1/b)
            self.assertGreaterEqual(b*w, 1)
            self.assertGreaterEqual(a*a*w, 1)
            self.assertEqual(w == F(1, n**4), b >= n**4)

    def test_mixed_words(self):
        for n, rate, d in product((10, 16, 24, 32), (F(7, 5), F(2)), (0, 1, 4)):
            q = F(1, n*n)
            if rooted(rate, 2*n) < n**4:
                continue
            for degree in (1, 2):
                for word in product((False, True), repeat=degree):
                    length = d+sum(n if long else 1 for long in word)
                    mark = prod(F(1) if long else q for long in word)
                    # At endpoint distance 4d, exp((a/4)*4d) = rate**d.
                    self.assertLessEqual(rate**d*mark, rooted(rate, length)*q**degree)
        # Dropping the intrinsic length price for a winding can lose the gain.
        self.assertLess(rooted(F(2), 0)*F(1, 32**2), 1)

    def test_paid_delays(self):
        for b, incoming in product((F(1, 3), F(2), F(17, 4)), (0, 1, 19, 201, 40001)):
            time = 0
            value = incoming
            while F(1, 4)**time*incoming > 2*b/3:
                value = (b+value)/4
                time += 1
            for t in range(time, time+8):
                self.assertEqual(value, b*(1-F(1, 4)**t)/3+F(1, 4)**t*incoming)
                self.assertLessEqual(value, b)
                value = (b+value)/4
        # The second channel may heat up before the first reaches its own cap.
        self.assertLessEqual(F(1, 4)*2, F(2, 3))
        self.assertGreater(F(1, 4)*100, F(2, 3))

    def test_volume_and_chords(self):
        for n, d, b in product((32, 96, 288, 864), (1, 4, 7), (F(1), F(3, 7))):
            u = F(d, n*n)
            self.assertEqual(n**4*b*u**2, b*d**2)
            self.assertEqual(6*n**4*b*u**2/2, 3*b*d**2)
            self.assertGreater(n**4*b*u, b*d**2)
            self.assertEqual(u <= F(1, 960), n**2 >= 960*d)

    def test_rooted_sum_and_scalar_pair(self):
        for R in (F(1), F(4, 3), F(5, 2)):
            coeff = (F(1, 5), F(3, 5), F(1, 5))
            for n in (16, 32, 48):
                for slots in product(range(1, 4), repeat=2):
                    u = F(1, n*n)
                    # Either local mark. Sum a conjugate pair with opposite imaginary parts.
                    val = sum(a*u**2/rooted(R, sum(slots)+j) for j, a in enumerate(coeff))
                    total = n**4*(val+val)/2
                    self.assertLessEqual(total, 1)
                    self.assertEqual(n**4*(val-val), 0)


class Columns(unittest.TestCase):
    def test_oriented_four(self):
        # Reversing exactly one ordered pair reverses a determinant.
        for m in (F(1, 32), F(9, 32), F(4)):
            for x in range(-4, 5):
                defect = F(x, 256)
                for volume in (F(1, 57), F(2)):
                    self.assertGreaterEqual(volume*(m+defect), volume/64)
                    self.assertLess(volume*(-m+defect), 0)
        # Saturation by two 2 by 2 blocks with four distinct columns.
        columns = ((1, 2, 0, 0), (0, 3, 0, 0), (0, 0, 1, 2), (0, 0, -1, 1))

        def det(matrix):
            if not matrix:
                return 1
            return sum((-1)**j*a*det([row[:j]+row[j+1:] for row in matrix[1:]])
                       for j, a in enumerate(matrix[0]))

        a, b, c, d = columns
        self.assertEqual(det(columns), 9)
        self.assertEqual(det((a, b, d, c)), -9)
        self.assertEqual(det((b, a, d, c)), 9)
        self.assertEqual(det((a, b, c, c)), 0)

    def test_signed_fraction(self):
        # The good set has 3/4 of the patch. Its signed integral discrepancy is zero.
        f = [F(0), F(1), F(8), F(0), F(0), F(1)]
        y = [F(2), F(3), F(4)]
        m = min(y)
        cost = sum(a-b for a, b in zip(y, f))/len(f)
        absolute = sum(abs(a-b) for a, b in zip(y, f))/len(f)
        patch = F(4, len(f))
        rho = F(3, 4)
        self.assertEqual(cost, 0)
        self.assertGreater(absolute, rho*patch*m)
        self.assertLessEqual(rho*patch*m-cost, sum(f)/len(f))
        # The numerator does not justify using the vacuum on the same good set.
        v = [0, 0, 0, 0, 8, 0]
        self.assertEqual(sum(v[:3]), 0)
        self.assertGreater(sum(v), 0)

    def test_retained_price(self):
        for denominator, ceiling, floor in product((1, 5), (6, 9), (F(1, 6), F(3, 2))):
            for r, t in product((F(1, 2), F(2, 3), F(1)), (F(0), F(1, 4), F(1, 2))):
                if t >= r:
                    continue
                err = t*floor
                amount = r*floor-err
                self.assertGreater((r-t)*floor/ceiling, 0)
                self.assertLessEqual((r-t)*floor/ceiling, amount/denominator)
                self.assertEqual(r*floor-r*floor, 0)

    def test_negative_spike(self):
        # F_j = 1 - j 1_(0,1/j] on the unit interval has mean zero and tends to 1.
        # For fixed clipping radius r, the lost negative tail tends to 1.
        for r in (0, 1, 4, 16):
            for j in (32, 64, 128, 256):
                bad = F(1, j)
                mean = bad*(1-j)+(1-bad)
                debit = bad*max(j-1-r, 0)
                clipped = bad*max(-r, 1-j)+(1-bad)
                self.assertEqual(mean, 0)
                self.assertEqual(mean+debit, clipped)
                self.assertEqual(debit, 1-F(1+r, j))


if __name__ == "__main__":
    unittest.main()
