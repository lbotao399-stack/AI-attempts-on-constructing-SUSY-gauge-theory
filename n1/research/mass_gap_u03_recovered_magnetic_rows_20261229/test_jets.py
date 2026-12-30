"""Exact small examples for the stationary jet, coefficient and band identities."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

# Row-major 2 by 2 matrices. All test arithmetic uses integers or rationals.
I = (1, 0, 0, 1)
O = (0, 0, 0, 0)
P = (1, 0, 0, 0)
J = (0, 1, -1, 0)


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def scale(a, x):
    return tuple(a*t for t in x)


def sub(x, y):
    return add(x, scale(-1, y))


def mul(x, y, *rest):
    a, b, c, d = x
    e, f, g, h = y
    z = (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
    return mul(z, *rest) if rest else z


def edge(x):
    a, b, c, d = map(abs, x)
    return max(a+b, c+d, a+c, b+d)


UNIT = (I, O, O)


def times(x, y, *rest):
    z = tuple(add(*(mul(x[i], y[k-i]) for i in range(k+1))) for k in range(3))
    return times(z, *rest) if rest else z


def minus(x, y):
    return tuple(map(sub, x, y))


def cap(x, q):
    return edge(x[0]) + (edge(x[1])+edge(x[2])) / q


def inv(z, l):
    _, a, b = z
    return (l, scale(-1, mul(l, a, l)), sub(mul(l, a, l, a, l), mul(l, b, l)))


def raw(h, u, w, d, t):
    y = times(minus(h, UNIT), u, w, d, h)
    lower = times(minus(UNIT, h), (O, y[1], t), h)
    return y, add(y[1], t, sub(y[2], lower[2]))


class Curved(unittest.TestCase):
    def test_inverse_and_noncommutation(self):
        l = (1, -2, 0, 1)
        q = F(1, 7)
        for a, b in product((P, I, J, (1, 2, 3, 4)), repeat=2):
            z = ((1, 2, 0, 1), scale(q, a), scale(q, b))
            w = inv(z, l)
            self.assertEqual(times(w, z), UNIT)
            self.assertEqual(times(z, w), UNIT)
            c, e = cap(z, q), edge(l)
            self.assertLessEqual(cap(w, q), e+e*c*e+e*c*e*c*e*q)
        self.assertNotEqual(mul(l, J, l), mul(l, l, J))

    def test_transported_quadratic(self):
        q = F(1, 3)
        r = scale(q, (0, 1, 2, 0))
        rot = (I, r, O)
        h = times(rot, (P, O, O), inv(rot, I))
        self.assertEqual(times(h, h), h)
        t = scale(q, (1, 1, 3, -2))
        u = (I, scale(q, J), scale(q, P))
        w = inv((I, scale(q, P), scale(q, J)), I)
        y, result = raw(h, u, w, UNIT, t)
        self.assertEqual(y[0], O)
        self.assertEqual(times(minus(UNIT, h), y, h), y)
        self.assertEqual(result, add(y[1], t, mul(sub(I, P), sub(y[2], t), P)))
        self.assertNotEqual(result, add(y[1], t, y[2]))
        self.assertNotEqual(result, raw(h, u, w, UNIT, O)[1])
        self.assertNotEqual(result, add(y[1], t, mul(sub(I, P), y[2], P)))

    def test_unprojected(self):
        for q, a, b, c in product((F(1), F(1, 4), F(1, 17)), (J, P), (I, J), (P, J)):
            h = ((1, 0, -2, 1), scale(q, a), scale(q, b))
            self.assertNotEqual(times(h, h), h)
            u = (b, scale(q, c), scale(q*q, J))
            d = (a, scale(q*q, b), scale(q, c))
            w = inv((I, scale(q, a), scale(q, b)), I)
            t = scale(q, c)
            y, result = raw(h, u, w, d, t)
            self.assertLessEqual(cap(times(u, d), q), cap(u, q)*cap(d, q))
            A = cap(h, q)
            B = (1+A)*cap(u, q)*cap(w, q)*cap(d, q)*A
            self.assertLessEqual(cap(y, q), B)
            self.assertLessEqual(edge(result), q*(B+edge(c))*(1+(1+A)*A))

    def test_gram_reserve(self):
        for l in (1, 2, 5, 10):
            # Free operator and inverse are the identity.
            delta = F(1, 2*l**68)
            z = add(I, scale(delta*l**54, J))
            s = delta*l**54
            w = scale(1/(1+s*s), sub(I, scale(s, J)))
            self.assertEqual(mul(z, w), I)
            self.assertEqual(mul(w, z), I)
            self.assertLessEqual(edge(w), 2*l**14)
            self.assertLessEqual(edge(sub(w, I)), 2*delta*l**82)

    def test_slot_order_and_fibre(self):
        order = [(i % 3)*4+i//3 for i in range(12)]
        self.assertEqual(sorted(order), list(range(12)))
        self.assertEqual(order[5], 9)
        for i in range(12):
            spin, color = divmod(i, 3)
            mate = 3*(spin ^ 1)+color
            self.assertEqual(3*((mate//3) ^ 1)+mate % 3, i)
            self.assertEqual((-1)**(mate//3), -(-1)**spin)
        # One nonzero row, then its transpose. Squaring avoids any root rounding.
        for row in ([F(i-4, 7) for i in order], [F(5, 7)]*12):
            square = sum(map(abs, row))**2
            bound = 12*sum(x*x for x in row)
            self.assertLessEqual(square, bound)
            self.assertEqual(square == bound, len(set(row)) == 1)

    def test_multisets_preserve_signed_multiplicities(self):
        def group(terms):
            weight = defaultdict(int)
            for a, word in terms:
                weight[tuple(sorted(word))] += a
            return {w: a for w, a in weight.items() if a}

        def evaluate(terms, values):
            return sum(a*prod(values[m] for m in word) for a, word in terms)

        x = [(5, "ab"), (-2, "ba"), (-3, "aa"), (2, "bb"), (-2, "bb")]
        y = [(3, "ba"), (-3, "aa")]
        z = [(3, "ba"), (-3, "ab")]
        self.assertEqual(group(x), group(y))
        self.assertNotEqual(group(x), group(z))
        for a, b in product(range(-2, 3), repeat=2):
            values = dict(a=F(a, 2), b=F(b, 3))
            self.assertEqual(evaluate(x, values), evaluate(y, values))
        self.assertEqual(evaluate(z, dict(a=1, b=1)), evaluate(x, dict(a=1, b=1)))
        self.assertNotEqual(evaluate(z, dict(a=1, b=2)), evaluate(x, dict(a=1, b=2)))

    def test_real_pair_and_graph(self):
        # A real example of K J = J conjugate(K). Paired entries can have opposite signs.
        for a, b in product(range(-3, 4), repeat=2):
            k = (a, b, -b, a)
            self.assertEqual(mul(k, J), mul(J, k))
            # Orthogonal projector onto graph x -> r x, with two identical spin slots.
            r = F(a+b, 9)
            g = scale(1/(1+r*r), (1, r, r, r*r))
            self.assertEqual(mul(g, g), g)
            self.assertEqual(g[0]+g[3], 1)
            self.assertEqual(g[0]+r*g[1], 1)
            self.assertEqual(g[2]+r*g[3], r)
            self.assertEqual(g[3], 1-g[0])


if __name__ == "__main__":
    unittest.main()
