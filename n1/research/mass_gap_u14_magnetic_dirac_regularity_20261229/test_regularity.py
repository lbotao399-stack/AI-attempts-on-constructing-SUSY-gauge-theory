"""Independent finite checks of signs, powers and resolution constants."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, pi, sin
from random import Random
import unittest


def add(*vv):
    return tuple(sum(row) for row in zip(*vv))


def mul(c, v):
    return tuple(c*a for a in v)


def inner(u, v):
    return sum(a.conjugate()*b for a, b in zip(u, v))


def j(v):
    a, b, c, d = v
    return tuple(x.conjugate() for x in (b, -a, d, -c))


def gamma(i, v):
    a, b, c, d = v
    return ((-1j*d, -1j*c, 1j*b, 1j*a), (-d, c, b, -a),
            (-1j*c, 1j*d, 1j*a, -1j*b), (c, d, a, b))[i]


def symbol(p, v):
    return add(*(mul(t, gamma(i, v)) for i, t in enumerate(p)))


def basis(i):
    return tuple(int(a == i) for a in range(4))


def real_form(rows, floor):
    # Quaternionic positive form. In these tests all complex operations
    # have small Gaussian integer components exactly representable in binary64.
    pairs = list(rows) + [j(v) for v in rows]

    def apply(x):
        return add(mul(floor, x), *(mul(inner(w, x), w) for w in pairs))
    return apply


def mixed(f, g, x, y):
    def one(a, b):
        return (inner(x, a(x))*inner(y, b(y)) + inner(x, a(j(y)))*inner(j(x), b(y))
                - inner(x, a(y))*inner(j(x), b(j(y))))
    return one(f, g) + one(g, f)


class Magnetic(unittest.TestCase):
    def test_symbol_and_real_structure(self):
        # The three color copies use the same spin matrices.
        for i in range(4):
            v = basis(i)
            self.assertEqual(j(j(v)), mul(-1, v))
            for a in range(4):
                self.assertEqual(j(gamma(a, v)), gamma(a, j(v)))
                for b in range(4):
                    self.assertEqual(inner(v, gamma(a, basis(b))), inner(gamma(a, v), basis(b)))
            for p in product(range(-2, 3), repeat=4):
                w = symbol(p, v)
                self.assertEqual(symbol(p, w), mul(sum(t*t for t in p), v))

    def test_order_and_elimination(self):
        random = Random(305)

        def vector():
            return tuple(complex(random.randint(-2, 2), random.randint(-2, 2))
                         for _ in range(4))
        x, y = basis(0), basis(2)
        for q in range(128):
            r, t = 1+q % 3, 1+q % 5
            f = real_form([vector() for _ in range(q % 3)], r)
            g = real_form([vector() for _ in range(q % 4)], t)
            v = vector()
            self.assertEqual(f(j(v)), j(f(v)))
            b, c, d = inner(y, f(y)), inner(x, f(y)), inner(x, f(j(y)))
            z = add(mul(b, x), mul(-c.conjugate(), y), mul(-d.conjugate(), j(y)))
            w = mixed(f, g, x, y)
            self.assertEqual(b*b*w, b*inner(z, g(z)) + inner(y, g(y))*inner(z, f(z)))
            self.assertEqual(w.imag, 0)
            self.assertGreaterEqual(w.real, 2*r*t)
            self.assertEqual(w, mixed(f, g, j(y), x))
        self.assertEqual(mixed(real_form([], 3), real_form([], 5), x, y), 30)
        # A signed input really can flip the sign.
        self.assertEqual(mixed(real_form([], -3), real_form([], 5), x, y), -30)

    def test_shifted_euler_gain(self):
        for k in range(9):
            z = Q(1, 2**k)
            c = z*z/4
            for q in (z, 2*z, 1, 3, 4, 16, 24, 32):
                # Independent quotient differentiation of -2q/((q+c)(q+c+1)).
                den = (q+c)*(q+c+1)
                slope = -2/den + 2*q*(2*(q+c)+1)/den**2
                gain = 4*q*(q*q-c*c-c)/den**2
                self.assertEqual(2*q*slope, gain)
                self.assertGreaterEqual(gain, Q(q)/4096)
                weight = (1+1/(q+c))/(1+1/(16+c))
                self.assertLessEqual(weight, 5/z**2)
                if q >= 16:
                    self.assertLessEqual(weight, 1)
                if q <= 4:
                    self.assertGreaterEqual(q*weight**2, Q(1, 4))
            self.assertLess(4*(c*c-c*c-c), 0)  # no uniform gain at the center

    def test_seams_and_shrinking_caps(self):
        for k in range(2, 10):
            d = 2.0**(-k)
            for shift in range(-3, 4):
                for t in (-d/32, 0, d/32):
                    # Four simultaneous maximal coordinate errors.
                    self.assertLess(8*sin(pi*(t+shift))**2 / d**2, 1)
                # One coordinate a full width from the center is outside.
                self.assertGreater(2*sin(pi*(d+shift))**2 / d**2, 2)
            self.assertLess(2*(d*d/32768), (d/32)**2)
        for k, power, start in product((1, 3, 5), (1, 4, 16), (1, 8)):
            p = Q(17, 3)
            width = Q(1, 8**k)
            m = start+ceil(p/width**power)+1
            self.assertLess(p, m*width**power)
            self.assertLessEqual(m*width**power, p+start+2)

    def test_resolvent_pole(self):
        # Exact reduced 2x2 skew block with frequency h. The independent
        # zero block has dimension four and residue exactly the identity.
        for n in (1, 2, 32, 96, 288, 10**6):
            gap = Q(1, 96)
            z = gap/(n+1)
            self.assertEqual(z/(gap-z), Q(1, n))
            for h in (gap, 2*gap, Q(1, 7)):
                inv = ((z/(z*z+h*h), -h/(z*z+h*h)),
                       (h/(z*z+h*h), z/(z*z+h*h)))
                mat = ((z, h), (-h, z))
                for a, b in product(range(2), repeat=2):
                    self.assertEqual(sum(mat[a][k]*inv[k][b] for k in range(2)), int(a == b))
                self.assertLessEqual(sum((z*inv[i][0])**2 for i in range(2)), Q(1, n*n))


if __name__ == "__main__":
    unittest.main()
