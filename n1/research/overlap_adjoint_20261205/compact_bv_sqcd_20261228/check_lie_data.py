"""Independent root sums, center laws, reality tests and exact SU(N) examples."""
from itertools import product
from math import comb, gcd
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

Simple = run_path(str(Path(__file__).with_name("lie_data.py")))["Simple"]


def unit(g, i):
    return tuple(int(j == i) for j in range(g.rank))


def inner(g, u, v):
    return (sp.Matrix([u])*g.k*sp.Matrix(v))[0]


def complement(v):
    return v[0]*v[5]-v[1]*v[4]+v[2]*v[3]


class LieData(unittest.TestCase):
    def test_structure_and_center(self):
        data = {"E6": (78, 12, 3, 3), "E7": (133, 18, 2, 2), "E8": (248, 30, 1, 1),
                "F4": (52, 9, 1, 1), "G2": (14, 4, 1, 1)}
        for n in range(1, 11):
            data[f"A{n}"] = ((n+1)**2-1, n+1, n+1, n+1)
            if n >= 2:
                data[f"B{n}"] = (n*(2*n+1), 2*n-1, 2, 1)
                data[f"C{n}"] = (n*(2*n+1), n+1, 2, 2//gcd(n, 2))
            if n >= 4:
                data[f"D{n}"] = (n*(2*n-1), 2*n-2, 4, 4 if n % 2 else 2)
        for name, (dim, hv, order, power) in data.items():
            g = Simple(name)
            self.assertEqual((g.dim, g.hdual, len(g.center), g.surviving_power()),
                             (dim, hv, order, power), name)
            self.assertEqual(g.k, g.k.T)
            self.assertTrue(all(x % 2 == 0 for x in g.k.diagonal()))
            # Adjoint as a complete sum of roots on every Cartan component.
            roots = sp.Matrix(g.positive_roots)*g.cartan
            self.assertEqual(2*roots.T*roots, (2*hv)*g.k)
            labels = tuple(roots[-1, :])
            adj = g.irrep(labels)
            self.assertEqual((adj.dimension, adj.trace_index, adj.reality), (dim, 2*hv, "real"))
            self.assertFalse(any(adj.center))
            self.assertEqual(g.matter(labels, 1, paired=False)["common_squark_R"], 0)
            self.assertEqual(g.matter(labels, 3, paired=False)["common_squark_R"], sp.Rational(2, 3))
            for i, j in product(range(order), repeat=2):
                pair = g.pairing(i, j)
                self.assertEqual(g.pairing(j, i), pair)
                self.assertTrue((pair*g.order(i)).is_Integer)
                self.assertTrue((hv*pair).is_Integer)
            for i in range(order):
                z = g.center[i]
                self.assertIsNotNone(g.center.index(tuple((-v) % 1 for v in z)))
                for j in range(g.rank):
                    self.assertEqual(inner(g, z, unit(g, j)) % 1, 0)

    def test_explicit_lifts_and_flux(self):
        for n in range(2, 10):
            a = Simple(f"A{n-1}")
            self.assertEqual(inner(a, a.lift(unit(a, 0)), a.lift(unit(a, 0))), sp.Rational(n-1, n))
            for s in range(1, n+1):
                if n % s == 0:
                    lift = tuple((x*(n//s)) % 1 for x in a.center[1])
                    test = a.center.index(lift)
                    self.assertEqual(a.surviving_power([test]), s//gcd(s, n//s))
            c = Simple(f"C{n}")
            m = c.lift(unit(c, n-1))
            self.assertEqual(inner(c, m, m), sp.Rational(n, 2))
            b = Simple(f"B{n}")
            m = b.lift(unit(b, 0))
            self.assertEqual(inner(b, m, m), 1)
            if n >= 4:
                d = Simple(f"D{n}")
                p, q = [d.lift(unit(d, j)) for j in [n-1, n-2]]
                self.assertEqual(inner(d, p, p), sp.Rational(n, 4))
                self.assertEqual(inner(d, q, q), sp.Rational(n, 4))
                self.assertEqual(inner(d, p, q), sp.Rational(n-2, 4))
        for name, idx, norm in [("E6", 0, sp.Rational(4, 3)), ("E7", 5, sp.Rational(3, 2))]:
            g = Simple(name)
            h = g.lift(unit(g, idx))
            self.assertEqual(inner(g, h, h), norm)
        for n in (2, 3, 4):
            g = Simple(f"A{n-1}")
            idx = [g.center.index(tuple((j*v) % 1 for v in g.center[1])) for j in range(n)]
            for flux in product(range(n), repeat=6):
                self.assertEqual(g.adjoint_residue([idx[j] for j in flux]), 2*complement(flux) % (2*n))
        # D4: both spin lifts are individually isotropic, mutual phase -1.
        d = Simple("D4")
        p, q = [d.center.index(tuple(x % 1 for x in d.lift(unit(d, j)))) for j in [2, 3]]
        self.assertEqual(d.surviving_power([p]), 1)
        self.assertEqual(d.surviving_power([q]), 1)
        self.assertEqual(d.adjoint_residue([p, 0, 0, 0, 0, q]), 6)

    def test_representations(self):
        for name, index, dim, trace, reality in [
            ("A1", 0, 2, 1, "quaternionic"), ("A2", 0, 3, 1, "complex"),
            ("C3", 0, 6, 1, "quaternionic"), ("D4", 3, 8, 2, "real"),
            ("B3", 2, 8, 2, "real"), ("D5", 4, 16, 4, "complex"),
            ("E6", 0, 27, 6, "complex"), ("E7", 5, 56, 12, "quaternionic"),
            ("E8", 6, 248, 60, "real"), ("F4", 3, 26, 6, "real"),
            ("G2", 0, 7, 2, "real")]:
            g = Simple(name)
            v = g.irrep(unit(g, index))
            self.assertEqual((v.dimension, v.trace_index, v.reality), (dim, trace, reality), name)
            self.assertEqual(g.dual_labels(v.dual), v.highest_weight)
            if reality != "real":
                with self.assertRaises(ValueError):
                    g.matter(v.highest_weight, 1, paired=False)
            else:
                self.assertEqual(g.matter(v.highest_weight, 1, paired=False)["real_color_dimension"], dim)
        # Lambda^j C^N, including self-dual middle degrees. The determinant
        # and trace formula here come independently from choosing subsets.
        for n in range(2, 11):
            a = Simple(f"A{n-1}")
            for j in range(1, n):
                v = a.irrep(unit(a, j-1))
                self.assertEqual((v.dimension, v.trace_index), (comb(n, j), comb(n-2, j-1)))
                self.assertEqual(v.dual, unit(a, n-j-1))
                self.assertEqual(v.reality, "complex" if 2*j != n else "quaternionic" if j % 2 else "real")
                self.assertEqual(v.center.count(0), gcd(n, j))
            for nf in range(1, 8):
                info = a.matter(unit(a, 0), nf)
                self.assertEqual(info["common_squark_R"], 1-sp.Rational(n, nf))
                self.assertEqual(info["one_loop_b0"], 3*n-nf)
                self.assertEqual(info["real_color_dimension"], 2*n*nf)
                self.assertEqual(info["allowed_center"], (0,))
        a = Simple("A2")
        self.assertEqual(a.matter([0, 0], 3)["common_squark_R"], None)
        for bad in ("D2", "H4", "E5", "B0", "A-2", "A2junk"):
            with self.assertRaises(ValueError):
                Simple(bad)
        with self.assertRaises(ValueError):
            a.irrep([-1, 0])
        with self.assertRaises(ValueError):
            a.fraction([10, 0, 0, 0, 0, 0])


if __name__ == "__main__":
    unittest.main(verbosity=2)
