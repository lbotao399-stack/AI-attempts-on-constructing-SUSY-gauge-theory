"""Rational checks of physical coordinates and the cutoff schedule."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
import unittest


class Physical(unittest.TestCase):
    def test_restriction_on_every_site_of_a_line(self):
        # Products of four such coordinates give the actual four-torus chart.
        for i, level, k, depth in ((0, 2, 1, 1), (1, 1, 2, 2), (0, 3, 1, 3)):
            d = 3**level
            n = 32*3**i*d*3**(k*depth)
            a = Q(1, 32*3**i*3**(k*depth))
            self.assertEqual(n*a, d)
            for j in range(n):
                y = Q(j, n)
                self.assertEqual(d*(y-Q(1, 2)), a*(j-Q(n, 2)))
                self.assertTrue(0 <= y < 1)

    def test_no_images_on_closed_box(self):
        for d in (9, 27, 81):
            for j in range(101):
                x = Q(j, 100)
                for offset in (-2, -1, 1, 2):
                    self.assertGreater(abs(d*(x-offset-Q(1, 2))), Q(d, 4))

    def test_exact_cell_mass(self):
        # Tensor products of piecewise constant profiles with boundaries
        # aligned to the mesh. The periods and test supports vary independently.
        for d in (9, 27, 81):
            n = 32*d
            sites = [Q(i, 32)-Q(d, 2) for i in range(n)]
            x = sum(0 <= a < Q(1, 8) for a in sites)
            y = sum(Q(1, 2) <= a < Q(3, 4) for a in sites)
            self.assertEqual(d**8 * Q(x, n)**4 * Q(y, n)**4, Q(1, 8)**4*Q(1, 4)**4)
            self.assertEqual(x, 4)
            self.assertEqual(y, 8)

    def test_depth_and_radius(self):
        for power, ell, cost, width in product((1, 3, 32), (0, 2, 11, 21),
                                                (1, 9, 31), (Q(1, 3), Q(1, 7))):
            d = 3**ell
            delta = width/d
            k = 0
            while 3**k * width**(power+2) <= cost:
                k += 1
            depth = k + (power+1)*ell
            self.assertGreater(d * 3**depth * delta**(power+2), cost)
            self.assertLessEqual(d * 3**(depth-1) * delta**(power+2), cost)
            m = 3 + ceil(cost/delta**power) + 1
            self.assertLess(cost, m*delta**power)
            self.assertLessEqual(m*delta**power, cost+3+2)

    def test_nonnegative_rows_with_contact(self):
        # The comparison includes the diagonal and requires no rank assumption.
        c = (Q(1, 4), Q(0), Q(1))
        b = (Q(3, 4), Q(1), Q(0))
        r, t = Q(1, 7), Q(19, 2)
        mult = (Q(0), Q(1, 5), Q(2))
        f = [r*a+x for a, x in zip(c, mult)]
        g = [t*a+x for a, x in zip(b, reversed(mult))]
        for i, j in product(range(3), repeat=2):
            self.assertLessEqual(r*t*c[i]*b[j], f[i]*g[j])


if __name__ == "__main__":
    unittest.main()
