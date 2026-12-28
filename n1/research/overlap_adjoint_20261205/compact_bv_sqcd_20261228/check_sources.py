"""All-rank, local and weighted BV tests. Run python3 -I -B -W error check_sources.py."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from runpy import run_path
import unittest

alg = run_path(str(Path(__file__).with_name("graded.py")))
Poly, variables, unit = (alg[k] for k in ("Poly", "variables", "unit"))


class Fiber:
    """S is the actual positive quadratic form. J need not be contiguous."""

    def __init__(self, n, s):
        self.n = n
        self.s = s
        self.all = tuple(range(n))
        self.a = [s.odd(i) for i in self.all]
        self.e = s.exp(n, n//2)
        self.e_inv = (-s).exp(n, n//2)
        self.l, self.p = variables(n, n)

    def d(self, f):
        # Direct divergence and Euler insertion, independent of conjugation.
        return -sum((f.even(i).odd(i) + self.a[i]*f.even(i) for i in self.all), Poly())

    def project(self, f, j):
        bits = sum(1 << i for i in j)
        return self.e_inv*Poly(((m, p), v) for (m, p), v in (self.e*f).items()
                               if (m & bits) == bits and not any(p[i] for i in j))

    def h(self, f, j):
        bits = sum(1 << i for i in j)
        out = Poly()
        for (m, a), coeff in (self.e*f).items():
            deg = len(j) + sum(a[i] for i in j) - (m & bits).bit_count()
            if deg:
                out[(m, a)] = -F(coeff, deg)
        return self.e_inv*sum((self.l[i]*self.p[i] for i in j), Poly())*out

    def integral_h(self, f):
        # Independently integrate (4), expanding (1-t^2)^j by binomial moments.
        out = Poly()
        l = sum((a*b for a, b in zip(self.l, self.p)), Poly())
        for (m, a), v in f.items():
            k = self.n + sum(a) - m.bit_count()
            term = l*Poly({(m, a): v})
            j = 0
            while term:
                beta = sum(F((-1)**i * comb(j, i), k-2*j+2*i) for i in range(j+1))
                out = out - beta*term
                j += 1
                term = F(1, j)*(self.s*term)
        return out


class Sources(unittest.TestCase):
    def test_full_and_partial_resolutions(self):
        n = 4
        (x, y, z, w), _ = variables(n, n)
        s2 = (x+2*z)*(y-w)
        s4 = s2 + F(1, 3)*z*w + F(2, 5)*x*z
        j, k = (0, 2), (1, 2, 3)
        for rank, s in [(0, Poly()), (2, s2), (4, s4)]:
            a = Fiber(n, s)
            self.assertEqual(a.e*a.e_inv, unit(n))
            self.assertEqual(bool(a.project(unit(n), a.all)), rank == 4)
            for m in range(1 << n):
                for deg in range(3):
                    for labels in combinations_with_replacement(range(n), deg):
                        p = tuple(labels.count(i) for i in range(n))
                        f = Poly({(m, p): 1})
                        df = a.d(f)
                        self.assertFalse(a.d(df))
                        self.assertEqual(a.h(f, a.all), a.integral_h(f))
                        self.assertEqual(a.project(a.project(f, j), k), a.project(f, a.all))
                        self.assertEqual(a.project(a.project(f, k), j), a.project(f, a.all))
                        for r in [j, k, a.all]:
                            h, proj = a.h(f, r), a.project(f, r)
                            self.assertEqual(a.d(h)+a.h(df, r), f-proj)
                            self.assertFalse(a.h(h, r))
                            self.assertFalse(a.h(proj, r))
                            self.assertFalse(a.project(h, r))
                            self.assertEqual(a.project(proj, r), proj)
                            self.assertEqual(a.d(proj), a.project(df, r))

    def test_sharp_beta_coefficients(self):
        # Contract the marked maps at A=0. The marked pairs and lambda(p)
        # fill precisely the missing directions. Each trace norm is two.
        for r in range(4):
            n = 2*r+2
            l, _ = variables(n, n)
            for k in range(6):
                f = Poly({(1, (0,)*(n-1)+(k,)): 1})
                top = ((1 << n)-1, (0,)*(n-1)+(k+1,))
                value = 0
                for marks in range(1 << r):
                    s = sum((l[2*i+1]*l[2*i+2] for i in range(r)
                             if (marks >> i) & 1), Poly())
                    a = Fiber(n, s)
                    # Each dependence on a fixed simple marked form is affine.
                    value += (-1)**(r-marks.bit_count())*a.h(f, a.all).get(top, 0)
                self.assertEqual(value, sum(F((-1)**i*comb(r, i), k+1+2*i)
                                            for i in range(r+1)))

    def test_weighted_master_defect(self):
        # A scalar x, two odd fields, translation and commuting rigid ghost.
        # Odd order is lambda_1, lambda_2, x*, tau. Even order is x,p1,p2,tau*,z.
        (l1, l2, b, tau), (x, p1, p2, u, z) = variables(4, 5)
        one = unit(5)
        sx, sl1, st = z*x*l1+tau, z*x, 3*z*z
        m = 4*z*z
        h = b*sx - p1*sl1 - u*st + F(1, 2)*p2*p2*m

        def delta(f):
            return (f.odd(2).even(0) - f.even(1).odd(0)
                    - f.even(2).odd(1) - f.even(3).odd(3))

        def s(f):
            return sx*f.even(0) + sl1*f.odd(0) + st*f.odd(3)

        def jet(f, order):
            return Poly(((mask, p), v) for (mask, p), v in f.items()
                        if p[4]+((mask >> 3) & 1) <= order)

        # Translation differentiation can lower the ghost order by one.
        eh, inverse = h.exp(5, 6), (-h).exp(5, 5)
        self.assertEqual(delta(h), z*l1)
        self.assertEqual(s(sx), z*tau*l1 + z*z*x*x + st)
        self.assertEqual(s(sl1), z*sx)
        for rho in [one, x*x*(one+x*l1*l2), l1*l2]:
            expected = (s(rho) + z*l1*rho - b*rho*s(sx)
                        - p1*rho*s(sl1) - m*p2*rho.odd(1))
            self.assertFalse(delta(delta(rho*eh)))
            self.assertEqual(jet(inverse*jet(delta(rho*eh), 5), 5), expected)
            self.assertFalse(jet(delta(eh*expected), 4))

    def test_nonabelian_gauge_ce(self):
        # SO(3), x and lambda a vector each, c^2 = (c2 c3,c3 c1,c1 c2).
        odd, even = variables(9, 9)
        l, c, b = odd[:3], odd[3:6], odd[6:]
        x, p, u = even[:3], even[3:6], even[6:]

        def cross(a, f):
            return [a[i-2]*f[i-1] - a[i-1]*f[i-2] for i in range(3)]

        def dot(a, f):
            return sum((v*w for v, w in zip(a, f)), Poly())

        def delta(f):
            return sum((f.odd(6+i).even(i) - f.even(3+i).odd(i)
                        - f.even(6+i).odd(3+i) for i in range(3)), Poly())

        hg = dot(b, cross(c, x)) - dot(p, cross(c, l))
        hc = -F(1, 2)*dot(u, cross(c, c))
        rho = dot(x, x) + dot(x, cross(l, l))
        self.assertFalse(delta(rho*(hg+hc)))
        self.assertTrue(delta((hg-hc)*(hg-hc)))  # wrong sign is detectable
        self.assertFalse(delta((hg+hc)*(hg+hc)))
        self.assertFalse(delta(rho*(hg+hc).exp(9, 3)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
