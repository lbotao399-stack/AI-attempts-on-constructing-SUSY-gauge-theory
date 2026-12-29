"""Exact checks on fields, derivative quotients, flavor and scalar counterterms."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path
import unittest
import sympy as sy

api = run_path(str(Path(__file__).with_name("operator_counts.py")))
Operators, sqcd = (api[k] for k in ("Operators", "sqcd"))
plain = api["_jets"]["counts"]


def dimensions(d):
    totals = Counter()
    for (w, q, (a, b)), m in d.items():
        totals[w, q] += (a+1)*(b+1)*m
    return totals


def by_weight(d):
    return Counter({w: sum(n for (k, _), n in d.items() if k == w)
                    for w, _ in d})


def scalars(op, mod=True):
    return {w: m for (w, q, spin), m in op.series(mod_derivatives=mod).items()
            if not any(q+spin)}


def color_tensor(n):
    """A Fierz-complete basis with trace normalization 1/2."""
    t = []
    for a in range(n):
        for b in range(a+1, n):
            m = sy.zeros(n)
            m[a, b] = m[b, a] = sy.Rational(1, 2)
            t.append(m)
            m = sy.zeros(n)
            m[a, b] = sy.I/2
            m[b, a] = -sy.I/2
            t.append(m)
        if a > 0:
            t.append(sy.diag(*([1]*a+[-a]+[0]*(n-a-1)))/sy.sqrt(2*a*(a+1)))
    return t


class Multiplets(unittest.TestCase):
    def test_pure_counts(self):
        families = {
            (2065, 1253): ("A1",), (2690, 1758): ("A2",),
            (2691, 1759): ("A3", "A4", "A6"),
            (2086, 1274): ("B2", "B3", "B4", "C2", "C3", "C5", "D5", "D6"),
            (2087, 1275): ("D4",),
            (2085, 1273): ("E6", "E7", "E8", "F4", "G2"),
        }
        for (raw6, free6), types in families.items():
            for key in types:
                g = Operators([key], 6).vector(0)
                raw = dimensions(g.series())
                if key not in ("E7", "E8"):
                    self.assertEqual(raw, {(w, (r,)): m for (w, r, _), m in plain(key, 6).items()})
                free = dimensions(Operators([key], 6, free=True).vector(0).series())
                extra = int(key[0] == "A" and key != "A1")
                r, f = by_weight(raw), by_weight(free)
                self.assertEqual([r[F(j, 2)] for j in range(6, 13)],
                                 [6, 24, 85, 196+4*extra, 460+36*extra, 960+180*extra, raw6])
                self.assertEqual([f[F(j, 2)] for j in range(6, 13)],
                                 [6, 24, 69, 156+4*extra, 318+36*extra, 636+156*extra, free6])
                primitive = dimensions(g.series(mod_derivatives=True))
                for (w, q), m in raw.items():
                    self.assertEqual(m, sum(comb(i+3, 3)*primitive[w-i, q]
                                            for i in range(int(w)+1) if not i or i < w))
                for (w, q), m in free.items():
                    self.assertLessEqual(m, raw[w, q])

    def test_flavor(self):
        for nc in (2, 3, 4, 7):
            for nf in (1, 2, 3, 5, 7):
                expected = 15 if nf == 1 else 19 if nc == nf == 2 else 17
                self.assertEqual(scalars(sqcd(nc, nf)), {0: 1, 2: 2, 4: expected})
                if nc == 2:
                    self.assertEqual(scalars(sqcd(nc, nf, flavor="enhanced")), {0: 1, 2: 1, 4: 9})
        for nc, nf in [(2, 2), (3, 1), (4, 3)]:
            full = dimensions(sqcd(nc, nf, 5, flavor="none").series())
            c = plain(f"A{nc-1}", 5, [1]+[0]*(nc-2), nf)
            self.assertEqual(full, {(w, (r, b)): m for (w, r, b), m in c.items()})

    def test_products(self):
        op = Operators(["A2", "G2"], 7).vector(0).vector(1)
        direct = dimensions(op.series())
        for mode in (False, True):
            sides = [dimensions(Operators([key], 7, free=mode).vector(0).series())
                     for key in ("A2", "G2")]
            if mode:
                direct = dimensions(Operators(["A2", "G2"], 7, free=True).vector(0).vector(1).series())
            prod = Counter()
            for (x, (r,)), m in sides[0].items():
                for (y, (s,)), n in sides[1].items():
                    if x+y <= 7:
                        prod[x+y, (r+s,)] += m*n
            self.assertEqual(direct, prod)
        # The two determinants of a 3 by 3 bifundamental and its conjugate.
        bifundamental = Operators(["A2", "A2"], 3).chiral(((1, 0), (0, 1)), (1,))
        self.assertEqual({q: m for (w, q, spin), m in bifundamental.series().items()
                          if w == 3 and not any(spin)}, {(-3,): 1, (3,): 1})

    def test_unprojected_free_words(self):
        for j in range(9):
            for letter, count in (("field", 2*(j+1)*(j+3)), ("plus", (j+1)*(j+2)),
                                  ("minus", (j+1)*(j+2)), ("scalar", (j+1)**2)):
                space = api["_jets_at"](j, letter, True)
                self.assertEqual(sum((a+1)*(b+1)*m for (a, b), m in space.items()), count)
        # Scalar chiral pair of opposite U(1) charges, charge-zero bilinears at weight two.
        op = Operators([], 4, charges=("R", "electric")).vector()
        op.chiral((), (1, 1)).chiral((), (1, -1))
        total = sum(v for (w, (_, b), s), v in op.series().items()
                    if w == 2 and b == 0 and s == (0, 0))
        self.assertEqual(total, 4)
        self.assertRaises(ValueError, op.series, mod_derivatives=True)
        self.assertRaises(ValueError, sqcd(3, 2, free=True).series, mod_derivatives=True)
        self.assertRaises(ValueError, sqcd, 3, 2, flavor="enhanced")

    def test_quartic(self):
        rand = Random(91021)
        for n in (2, 3, 4, 5):
            def gram():
                x = sy.Matrix(n, 3, lambda i, j: rand.randint(-3, 3)+sy.I*rand.randint(-3, 3))
                return (x*x.H).expand()
            a, b = gram(), gram()
            t = color_tensor(n)
            s, d = (a+b)/2, (a-b)/2
            q = sy.Matrix([[sy.expand(2*((a*x*y).trace()+(b*y*x).trace())) for y in t] for x in t])
            w = sy.Rational(2*(n*n-4), n)*(s*s).trace()+2*(1+sy.Rational(2, n*n))*s.trace()**2
            w += 2*n*((d*d).trace()-d.trace()**2/n)
            self.assertEqual(sy.expand(sum(q[i, j]*q[j, i] for i in range(q.rows)
                                          for j in range(q.cols))-w), 0)
            self.assertEqual(sy.expand(q.trace()-sy.Rational(n*n-1, n)*(a+b).trace()), 0)
            mu2 = sum((2*(d*x).trace())**2 for x in t)
            self.assertEqual(sy.expand(mu2-2*((d*d).trace()-d.trace()**2/n)), 0)


if __name__ == "__main__":
    unittest.main()
