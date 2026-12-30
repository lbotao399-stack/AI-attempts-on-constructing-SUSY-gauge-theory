"""Exact finite regressions for windows, singular contacts and the transfer."""
from fractions import Fraction as Q
from itertools import product
import unittest


def mask(k, d):
    return max(0, min(1, k*d-1))


def shell(k, d):
    return mask(k+1, d)-mask(k, d)


def multiply(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def chord(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


class Separated(unittest.TestCase):
    def test_rational_circle(self):
        points = [circle(Q(i, 4)) for i in range(-7, 8)] + [(-1, 0)]
        for x, y in product(points, repeat=2):
            a, b = (1, 0), (1, 0)
            for k in range(28):
                self.assertLessEqual(chord(a, b), k*k*chord(x, y))
                # A saturated separated profile can be nonzero on at most
                # one of the two orders. Test its unit upper envelope.
                f = int(4*a[0] > 1 and 4*b[0] < -1)
                g = int(4*b[0] > 1 and 4*a[0] < -1)
                self.assertLessEqual(f+g, 4*k*k*chord(x, y))
                a, b = multiply(a, x), multiply(b, y)

    def test_partition_of_unity(self):
        for d in (Q(0), Q(1, 11), Q(3, 8), Q(5, 4), Q(2), Q(8), Q(16)):
            s = 0
            for k in range(45):
                p = shell(k, d)
                self.assertTrue(0 <= p <= 1)
                self.assertEqual(p * mask(2*(k+1), d), p)
                s += p
                self.assertEqual(s, mask(k+1, d))
            self.assertEqual(s, int(d > 0))

    def test_contacts_can_diverge(self):
        # An exact contact and a drifting near contact with unrestricted
        # mass. A fixed test away from contact ignores both eventually.
        for n in (8, 32, 128, 512):
            atoms = [(0, n**9), (Q(1, n), n**5), (Q(3, 4), Q(1, 3)), (Q(4), Q(2, 7))]
            self.assertGreater(sum(r for _, r in atoms), n**9)
            self.assertGreater(sum(d*r for d, r in atoms), n**4)
            h = lambda d: max(0, 2*d-1)
            truncated = sum(h(d)*r*shell(j, d) for j in range(4) for d, r in atoms)
            self.assertEqual(truncated, sum(h(d)*r for d, r in atoms))
            self.assertEqual(truncated, Q(13, 6))
            for j in range(4):
                self.assertEqual(sum(x*shell(j, d) for d, x in atoms[:2]), 0)

    def test_compactification(self):
        for mass, price, reading in product((Q(0), Q(2, 5), Q(10**12)),
                                            (Q(1, 12), Q(1), Q(91)),
                                            (Q(-3), Q(0), Q(7, 9))):
            a = mass/(price+mass)
            b = reading*mass/(price+mass)
            self.assertTrue(0 <= a < 1)
            self.assertEqual(price/(1-a)*b, reading*mass)
            if a >= Q(9, 10):
                self.assertGreaterEqual(mass, 9*price)

    def test_separate_success_sets(self):
        # Cofinal success sets for the two prices can be disjoint.
        for j in range(1, 64):
            q = 1+Q((-1)**j, j)
            self.assertTrue(q <= 1 if j % 2 else q >= 1)
            self.assertNotEqual(q, 1)
        # Finite intersections can still select one strictly increasing
        # cutoff, where the allowed test for period i is divisibility by 2^i.
        last = 0
        for j in range(30):
            cutoff = 2**j
            self.assertGreater(cutoff, last)
            self.assertTrue(all(cutoff % 2**i == 0 for i in range(j+1)))
            last = cutoff

    def test_two_moving_slots(self):
        # Degree-two profiles, a fixed nonsymmetric source matrix and exact
        # Simpson integration of the cubic derivative in the shift parameter.
        a = [[Q(3), Q(7)], [Q(5), Q(2)]]
        read = lambda x, y: sum(a[i][j]*x[i]*y[j] for i, j in product(range(2), repeat=2))
        f = lambda t: (1-t*t, 1+t)
        g = lambda t: (1+2*t, (1-t)**2)
        df = lambda t: (-2*t, 1)
        dg = lambda t: (2, -2*(1-t))
        variation = lambda t: read(df(t), g(t)) + read(f(t), dg(t))
        simpson = lambda v: (v(Q(0))+4*v(Q(1, 2))+v(Q(1)))/6
        self.assertEqual(simpson(variation), read(f(1), g(1))-read(f(0), g(0)))
        self.assertNotEqual(simpson(variation), simpson(lambda t: read(df(t), g(t))))

    def test_cancel_common_grid_value(self):
        # The central reading itself may be much larger than the residual.
        for a, b, center in product((Q(0), Q(1, 11), Q(5), Q(10**22)), repeat=3):
            left, right = a*center+Q(1, 10**6), b*center-Q(3, 10**5)
            self.assertEqual(left*b-right*a, (b+30*a)/10**6)
            self.assertLessEqual((left-1)*b-(right+1)*a, left*b-right*a)


if __name__ == "__main__":
    unittest.main()
