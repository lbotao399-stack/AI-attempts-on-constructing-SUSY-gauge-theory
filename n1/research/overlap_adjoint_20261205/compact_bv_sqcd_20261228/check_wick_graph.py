"""Exact finite graph and translation-jet checks in wick_products.md and wick_ward.md."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

r = run_path(str(Path(__file__).with_name("wick_graph.py")))
Edge, Graph, newton = r["Edge"], r["Graph"], r["newton"]
diameter2, simplex = r["diameter2"], r["simplex"]


def small_graph(size, pairs):
    return Graph(size, [Edge(i, j, 1, lambda p: F(1, 1+abs(p[0]))) for i, j in pairs],
                 1, 4, lambda points: int(diameter2(points) <= 16))


def check_jets(test, g):
    block = g.vertices
    total = g.counter(block)
    test.assertTrue(total)
    exponents = list(simplex((len(block)-1)*g.dim, g.degree(block)))
    values = [0]*len(exponents)
    for pos, weight in g.grid(block):
        d = weight*g.reading(pos)
        if not d:
            continue
        x = r["flatten"](pos[1:])
        for i, alpha in enumerate(exponents):
            values[i] += d*prod(t**j for t, j in zip(x, alpha, strict=True))
    test.assertEqual(values, [0]*len(exponents))


class Local(unittest.TestCase):
    def test_newton(self):
        for deg in range(5):
            grid = list(simplex(3, deg))
            for offset in ((-1, 2, -3), (0, 0, 0), (4, 2, 0), (5, -2, 3)):
                for a in grid:
                    def mon(z):
                        return prod(t**p for t, p in zip(z, a, strict=True))
                    self.assertEqual(mon(offset), sum(newton(offset, m, deg)*mon(m)
                                                       for m in grid))

    def test_nested(self):
        # A proper double-edge subtraction inside an overlapping triangle.
        g = small_graph(3, [(0, 1), (0, 1), (0, 2), (1, 2)])
        check_jets(self, g)
        close = ((0,), (1,), (12,))
        expected = g.reading(close[:2], (0, 1))*F(1, 13)*F(1, 12)
        self.assertEqual(g.reading(close), expected)
        self.assertNotEqual(g.reading(((0,), (0,), (12,))),
                            F(1, 13**2))
        # The two connected components also test simultaneous disjoint clusters.
        h = small_graph(4, [(0, 1), (1, 0), (2, 3), (3, 2)])
        for a, b in [(0, 0), (0, 1), (-1, 2)]:
            x = [(0,), (a,), (0,), (b,)]
            self.assertEqual(h.reading(x),
                             h.reading(x[:2], (0, 1))*h.reading(x[2:], (2, 3)))

    def test_four_dimensional(self):
        # A regularized massless spin component with engineering weight 3.
        def kernel(p):
            return F(p[2], (1+sum(x*x for x in p))**2)
        g = Graph(2, [Edge(0, 1, 3, kernel), Edge(1, 0, 3, kernel)], 4, 3,
                  lambda points: int(diameter2(points) <= 9))
        check_jets(self, g)
        # A contact joined by one leaf is never subtracted.
        h = Graph(3, [Edge(0, 1, 4, lambda p: -int(all(t == 0 for t in p))),
                      Edge(1, 2, 3, kernel)], 4, 3, lambda points: 1)
        self.assertFalse(h.counter(h.vertices))
        self.assertEqual(h.reading([(0,)*4, (0,)*4, (0, 0, -1, 0)]), -F(1, 4))

    def test_white_transfer(self):
        # A one-dimensional delta edge forces the first two vertices to coincide.
        # Compare full subtraction to merging first, as in white_transfer.md.
        def line(p):
            return F(1, 1+abs(p[0]))
        def cutoff(points):
            return int(sum((u[0]-v[0])**2 for i, u in enumerate(points)
                           for v in points[:i]) <= 16)
        full = Graph(3, [Edge(0, 1, 1, lambda p: int(p[0] == 0)),
                         Edge(0, 2, 1, line), Edge(1, 2, 1, line)], 1, 4, cutoff)
        reduced = Graph(2, [Edge(0, 1, 1, line)]*2, 1, 4, cutoff)
        diff = {k: full.reading([(0,), (0,), (k,)])-reduced.reading([(0,), (k,)])
                for k in range(-5, 6)}
        extra = sum(line([k])**2 for k in (-4, -3, 3, 4))
        self.assertEqual(diff[0], extra)
        self.assertTrue(all(not v for k, v in diff.items() if k))
        # In four dimensions the rotational average of the squared derivative
        # kernel is one and the universal radial cutoff ratio is sqrt(2).
        angular = 1-8*F(1, 4)+16*F(1, 8)
        self.assertEqual(angular, 1)
        c = sp.Rational(1, 2)/sp.pi**2
        self.assertEqual(sp.simplify(angular*c*c*2*sp.pi**2*sp.log(sp.sqrt(2))
                                     - sp.log(2)/(4*sp.pi**2)), 0)

    def test_scalar_stress(self):
        # Check the local continuum example without numerical Fourier transforms.
        y = sp.Matrix(sp.symbols("y:4", real=True))
        s = y.dot(y)
        k = (sp.eye(4)-4*y*y.T/s)/s**2
        l = -k*k.T+sp.eye(4)*sp.trace(k*k.T)/2
        expected = (5*sp.eye(4)-8*y*y.T/s)/s**4
        self.assertEqual(sp.simplify(l-expected), sp.zeros(4))
        for j in range(4):
            self.assertEqual(sp.simplify(sum(sp.diff(expected[i, j], y[i])
                                             for i in range(4))), 0)
        def lap(f):
            return sum(sp.diff(f, x, 2) for x in y)
        self.assertEqual(sp.diff(lap(lap(y[0]*s**2)), y[0]), 384)
        # The rotation-equivariant derivative split gives the desired primitive.
        z = sp.Matrix(sp.symbols("z:4"))
        for degree in (1, 3, 5):
            symbol = z[1]*z.dot(z)**((degree-1)//2)
            primitive = -sp.Matrix([sp.diff(symbol, t)/degree for t in z])
            self.assertEqual(sp.expand(symbol+z.dot(primitive)), 0)


if __name__ == "__main__":
    unittest.main()
