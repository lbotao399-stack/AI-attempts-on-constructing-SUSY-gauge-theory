"""Author checks for local_ward.md, local_transfer.md and local_bv.md.

Run with python3 -I -B -W error check_local_ward.py. The scale test checks
the transfer algebra on exact, nonuniform finite inputs, not the estimates
on the fitted RG trajectory.
"""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

here = Path(__file__).resolve().parent
wc = run_path(str(here / "ward_contacts.py"))
ci = run_path(str(here / "clover_interval.py"))
Poly, variables, unit = (wc[k] for k in ("Poly", "variables", "unit"))
G, chi, C = run_path(str(here.parent / "check_ward_mass_response.py"))["donor_spin"]()


def restrict(f, m):
    """Set the first m even variables to zero."""
    return Poly(((b, p), v) for (b, p), v in f.items() if not any(p[:m]))


class LocalWard(unittest.TestCase):
    def test_clover_bound(self):
        # Check a small nontrivial polynomial by integrating an independent
        # four-variable expansion term by term against the arcsine moments.
        xs = sp.symbols("x1:5")
        r = sum(xs)/4
        # U_1(r) / 2 = r
        q = sum(r**i for i in range(8))
        p = r**8
        x, y = xs[:2]

        def mean(poly):
            return sum(c*sp.prod(sp.binomial(2*i, i)/4**i for i in e)
                       for e, c in sp.Poly(poly, *xs).terms())

        top = mean(x*y*(2-x-y)*q/4+p/2)
        width = 2*mean((1-r)*p)
        self.assertEqual(ci["enclose"](2), (top-width, top))
        lo, hi = ci["enclose"]()
        self.assertLess(Fraction("0.256745912839985"), 3*lo)
        self.assertLess(3*hi, Fraction("0.256745912840993"))
        self.assertLess(lo, hi)
        self.assertEqual(ci["outward"]((3*lo, 3*hi), 15),
                         ("0.256745912839985", "0.256745912840993"))
        with self.assertRaises(ValueError):
            ci["enclose"](0)

    def test_charge_and_shift(self):
        self.assertEqual(chi.T*C, C*chi)
        for i, j in combinations(range(4), 2):
            for gamma in G:
                r = G[i]*G[j]*gamma
                s = r*C.inv()
                self.assertNotEqual(s.det(), 0)
                self.assertEqual(chi*s, -s*chi.T)
                for sign in [-1, 1]:
                    w = next(v for v in (chi.T-sign*sp.eye(4)).nullspace())
                    f = (s*w).conjugate().T
                    f = f/(f*s*w)[0]
                    self.assertEqual(f*chi, -sign*f)
                    self.assertEqual((f*s*w)[0], 1)
        # Use two colors, a moving spinor and the donor charge convention.
        a, e, o, z = variables(4, 0)[0]
        f, w = sp.Matrix([[2, 1, -1, 0]]), sp.Matrix([1, -1, 2, 3])
        h, y = [-1, 2], [3, -2]
        row = f*G[0]*G[1]*G[2]
        t = [int(y[b])*int(v)*a for b in range(2) for v in row]
        s = [int(h[b])*int(v)*(e+3*o) for b in range(2) for v in w]
        inverse = sp.diag(C.inv(), C.inv())
        cross = sum((int(inverse[i, j])*t[i]*s[j] for i, j in product(range(8), repeat=2)),
                    Poly())
        expected = int((row*C.inv()*w)[0])*sum(i*j for i, j in zip(y, h))
        self.assertNotEqual(expected, 0)
        self.assertEqual(cross, expected*a*(e+3*o))
        self.assertEqual(cross.odd(0).odd(1), expected*unit(0))
        self.assertEqual(cross.odd(1).odd(0), -expected*unit(0))
        self.assertEqual(cross*(z*a), Poly())

    def test_prices_and_six_readings(self):
        # V_3 on two colors of slots means two adjoint occurrences.
        pairs = list(combinations(range(12), 2))
        basis = {p: j for j, p in enumerate(pairs)}
        rows = []
        for i, j in combinations(range(3), 2):
            d = sp.zeros(3)
            d[i, j], d[j, i] = 1, -1
            matrix = sp.kronecker_product(sp.eye(4), d)
            action = sp.zeros(len(pairs))
            for l, (a, b) in enumerate(pairs):
                for k in range(12):
                    if matrix[k, a] and k != b:
                        action[basis[tuple(sorted((k, b)))], l] += (
                            matrix[k, a]*(1 if k < b else -1))
                    if matrix[k, b] and k != a:
                        action[basis[tuple(sorted((a, k)))], l] += (
                            matrix[k, b]*(1 if a < k else -1))
            rows.append(action)
        system = sp.Matrix.vstack(*rows)
        self.assertEqual(len(pairs)-system.rank(), 6)
        for l, r in combinations(range(4), 2):
            v = sp.zeros(len(pairs), 1)
            for b in range(3):
                v[basis[3*l+b, 3*r+b]] = 1
            self.assertEqual(system*v, sp.zeros(system.rows, 1))
        mixed, failed, pure = set(), set(), set()
        for u, e, o, y in product((None, "U9", "U7"), range(11), range(11), range(11)):
            if e+o+y == 0:
                continue
            # D and B in twice the units of local_transfer.md.
            d = {None: 0, "U9": -1, "U7": 1}[u]+3*e+5*o+8*y
            b = int(u is not None)+e+o+2*y
            types = tuple(sorted(([u] if u else [])+["E"]*e+["O"]*o+["Y"]*y))
            if d-b < 2:
                failed.add(types)
            if d <= 8 and b % 2 == 0:
                (mixed if u else pure).add(types)
        self.assertEqual(mixed, wc["TYPES"])
        self.assertEqual(pure, {("E", "E"), ("E", "O"), ("Y",)})
        self.assertEqual(failed, {("E", "U9")})

    def test_nonuniform_two_pass(self):
        side = 3
        # Different maps among siblings, arbitrary signed forcing in two
        # simultaneous marked experiments. P reads six of eight entries.
        proj = sp.eye(8)[:6, :]
        raw = sp.eye(8)[:, :6]
        data = []
        for level in range(2):
            forces = tuple(sp.Matrix(8, 2, lambda a, b:
                                     ((a+1)*(j+3)+b*(j+4)+level) % 13-6)
                           for j in range(side**(4*level)))
            basis = []
            for label in range(9):
                matrix = 3*sp.eye(8)
                k, h = (label+level) % 6, (label+2+level) % 6
                matrix[k, h] += (-1)**label
                matrix[6, h], matrix[k, 7] = 1, -1
                matrix[7, 6] = 1
                basis.append(matrix/side**4)

            def transfer(j, f, matrices=basis):
                return matrices[(j*7+j//11) % 9]*f

            data.append(wc["Step"](side, proj, forces, transfer))
        c = wc["calibrate"](data, raw)
        # Independent forward accumulation, no use of Q, z or inverse.
        fields = c.vertices
        self.assertEqual(len(fields), 3**8)
        self.assertNotEqual(fields[0], fields[side**4])
        for s in (1, 0):
            step = data[s]
            parents = [x.copy() for x in step.forcing]
            for child, f in enumerate(fields):
                parents[child//side**4] += step.transfer(child, f)
            fields = parents
            self.assertEqual(fields, c.trajectory[s])
            for j, f in enumerate(fields):
                self.assertEqual(proj*f, c.readings[s][j])
                self.assertEqual(proj*c.remainders[s][j], sp.zeros(6, 2))
        self.assertEqual(proj*fields[0], sp.zeros(6, 2))
        self.assertNotEqual(fields[0], sp.zeros(8, 2))
        with self.assertRaises(ValueError):
            wc["calibrate"](data+[data[-1]], raw)
        with self.assertRaises(ValueError):
            wc["calibrate"](data, raw[:, 1:])

    def test_scalar_and_source_lift(self):
        labels = ("U9", "E", "E", "E", "O", "U7")
        n, m, ne = len(labels), 3, len(labels)+4
        odd, even = variables(n+m+1, ne)
        a, e, f, g, o, s = odd[:n]
        y = odd[n:n+m]
        u, b1, b2 = even[:m]
        star, z = even[m:m+n], even[-1]
        # A nonzero EE pair is deliberately allowed as a stress test for log.
        keep = 2*a*e+3*f*o+11*e*f
        direct = 5*s*g-7*a*o
        fourth = -13*a*g*e*f
        empty = (keep+direct+fourth).exp(ne, 3)
        k = wc["scalar_subtraction"](empty, labels)
        self.assertEqual(k, 2*a*e+direct+fourth)
        self.assertEqual(wc["scalar_subtraction"](empty, labels, False), k-fourth)
        with self.assertRaises(ValueError):
            wc["scalar_subtraction"](empty+o, labels)
        p, q = 4*a*e-3*a*g, 2*a*f
        shear = wc["SourceShear"](n, ne, [-k, p, q])
        pull, delta = shear.pull, shear.laplacian
        base = unit(ne)+2*b1+5*b2+b1*b2+3*e*f+7*s*o
        full = u.exp(ne, 3)*base
        self.assertEqual(restrict(pull(full), m),
                         (-k).exp(ne, 3)*(unit(ne)+2*p+5*q+p*q+3*e*f+7*s*o))
        self.assertEqual(pull(pull(full), inverse=True), full)
        self.assertEqual(pull(star[0]), star[0]-y[0]*k.odd(0)
                         +y[1]*p.odd(0)+y[2]*q.odd(0))
        # The constant supersymmetry ghost and one odd spectator are untouched.
        f0 = (u*b1+star[1]*e+star[0]*b2)*(z+star[2]*star[3])*(y[0]+f*g*o+odd[-1])
        expressions = [f0, full, star[0]*b1]+[x*y0 for x, y0 in product(odd+even, repeat=2)]
        for f0 in expressions:
            self.assertEqual(pull(pull(f0), inverse=True), f0)
            self.assertEqual(delta(pull(f0)), pull(delta(f0)))
            self.assertEqual(delta(delta(f0)), Poly())
        probe = star[0]*b1
        self.assertNotEqual(delta(pull(probe, lift=False)), pull(delta(probe)))
        # Independently check (5) and the fourth-order sign in (3).
        for i in range(n):
            self.assertEqual(pull(full).odd(i), pull(full.odd(i)) +
                             sum((h.odd(i)*pull(full.even(j))
                                  for j, h in enumerate([-k, p, q])), Poly()))


if __name__ == "__main__":
    unittest.main()
