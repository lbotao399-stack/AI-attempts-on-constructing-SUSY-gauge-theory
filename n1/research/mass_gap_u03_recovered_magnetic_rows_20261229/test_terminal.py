"""Finite exact checks of transports, column weights and signed comparisons."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
import unittest


def multiply(x, y):
    a, b, c, d = x
    w, i, j, k = y
    return (a*w-b*i-c*j-d*k, a*i+b*w+c*k-d*j,
            a*j-b*k+c*w+d*i, a*k+b*j-c*i+d*w)


def inverse(x):
    a, b, c, d = x
    return a, -b, -c, -d


def product_along(links):
    out = (1, 0, 0, 0)
    for x in links:
        out = multiply(out, x)
    return out


def rotation(x):
    columns = []
    for i in (1, 2, 3):
        v = tuple(int(i == j) for j in range(4))
        columns.append(multiply(multiply(x, v), inverse(x))[1:])
    return tuple(zip(*columns))


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def lift(x):
    return tuple(tuple(x[i//4][j//4]*int(i % 4 == j % 4)
                       for j in range(12)) for i in range(12))


def phase(i):
    return 1 if i % 2 == 0 else -1


def reflected(x, imag_sign):
    # Real and imaginary parts independently, with conjugation on the second.
    return tuple(tuple(phase(i)*phase(j)*imag_sign*x[i ^ 1][j ^ 1]
                       for j in range(12)) for i in range(12))


class Terminal(unittest.TestCase):
    def test_ordered_paths_and_inverse(self):
        a = (Q(3, 5), Q(4, 5), 0, 0)
        b = (Q(5, 13), 0, Q(12, 13), 0)
        self.assertNotEqual(rotation(multiply(a, b)), rotation(multiply(b, a)))
        for length in range(5):
            for word in product((a, b, inverse(a), inverse(b)), repeat=length):
                x = product_along(word)
                self.assertEqual(multiply(x, inverse(x)), (1, 0, 0, 0))
                self.assertEqual(inverse(x), product_along(map(inverse, reversed(word))))
                expected = rotation((1, 0, 0, 0))
                for u in word:
                    expected = mm(expected, rotation(u))
                self.assertEqual(expected, rotation(x))

    def test_two_paths_and_spin_phases(self):
        a = lift(rotation((Q(3, 5), Q(4, 5), 0, 0)))
        b = lift(rotation((Q(5, 13), 0, Q(12, 13), 0)))
        for part in (1, -1):
            x = tuple(tuple(i*i + 3*j - i*j - part for j in range(12))
                      for i in range(12))
            y = reflected(x, part)
            self.assertEqual(reflected(y, part), x)
            for i, j in product(range(12), repeat=2):
                self.assertEqual(-phase(j)*x[i][j ^ 1], phase(i)*part*y[i ^ 1][j])
            z = mm(a, mm(x, b))
            self.assertEqual(reflected(z, part), mm(a, mm(y, b)))
            self.assertNotEqual(reflected(z, part), mm(b, mm(y, a)))

    def test_shear(self):
        # m identical orthogonal graph columns and squared volume.
        # Compare each binomial term to the corresponding exponential term.
        for n, B in product((1, 2), (Q(1, 7), Q(2), Q(9))):
            m = 6*n**4
            b = B/(2*n*n)
            self.assertEqual(m*b*b/2, 3*B*B/4)
            exact = (1+b*b)**m
            for k in range(m+1):
                self.assertLessEqual(comb(m, k)*(b*b)**k, (m*b*b)**k/factorial(k))
            self.assertLessEqual(exact, sum((m*b*b)**k/factorial(k) for k in range(m+1)))
            self.assertGreater((1+b)**(2*m), exact)

    def test_haar_and_final_floor(self):
        # Q8 with uniform probability. Each point is repeated on four links,
        # and exp(-alpha) is 1/2. The cost is integral on this set.
        group = [tuple(s*int(i == j) for j in range(4))
                 for i, s in product(range(4), (-1, 1))]
        floor = Q(1, 2)**16
        weights = list(range(8))
        output = [Q(0) for _ in group]
        for u, w in zip(group, weights):
            self.assertEqual(set(multiply(inverse(u), v) for v in group), set(group))
            raw = [Q(1, 2)**(4*sum((x-y)**2 for x, y in zip(u, v))) for v in group]
            norm = sum(raw)/len(group)
            self.assertLessEqual(norm, 1)
            self.assertGreaterEqual(min(raw)/norm, floor)
            for j, a in enumerate(raw):
                output[j] += w*a/norm/len(group)
        self.assertEqual(sum(weights), sum(output))
        self.assertGreaterEqual(min(output), floor*sum(weights)/len(group))

    def test_signed_subset(self):
        # Only two of four Haar atoms are retained. The first exceeds the
        # allowed relative loss on its own. The signed integral is sharp.
        c, theta = Q(3, 4), Q(1, 48)
        share, lower = Q(1, 2), Q(4)
        for offset in (Q(1, 10**40), Q(1), Q(10**40)):
            f = [offset*x for x in (1, 8, 0, 0)]
            v = [offset*x for x in (4, 8)]
            z = [offset*x for x in (4, 6)]
            y = [c*x + offset/8 for x in z]
            loss = [a-w+c*(b-d) for a, w, b, d in zip(y, f, v, z)]
            self.assertTrue(all(a >= c*d for a, d in zip(y, z)))
            self.assertEqual(sum(loss), theta*sum(v))
            self.assertGreater(sum(max(0, x) for x in loss), theta*sum(v))
            self.assertGreaterEqual(sum(f)/4, (c-theta)*share*lower*offset)
            self.assertGreater(sum(loss)+offset/100, theta*sum(v))

    def test_common_log_shift(self):
        # Positive rational factors represent exponentiated action terms.
        for a, z, g, d in product((Q(1, 9), Q(1), Q(7)), repeat=4):
            for base in (Q(1, 2**256), Q(2**256)):
                c = a/(g*d*z)
                y, v = base*a, base*g*d*z
                self.assertEqual(c*v, y)
                self.assertGreater(c*v*(1+Q(1, 100)), y)
                self.assertEqual(y/v, c)


if __name__ == "__main__":
    unittest.main()
