"""Counting, Schur, small-block, heat crossover and logarithm checks."""
from fractions import Fraction as F
from math import exp, gamma, log, pi
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre

here = Path(__file__).parent
lv = run_path(str(here/"light_vectors.py"))
Model, strata = lv["Model"], lv["strata"]
volume = run_path(str(here/"sqcd_volume.py"))


def u3_log_term(t, order=64):
    """All roots selected in (8), G=1 with s_c<=1, L divided by det M squared.

    Integrate s_3 analytically in x=s_1/s_2, y=s_2/s_3, with 2*s_1<=t.
    Split x at x=t/(2*y). The second piece uses dx/x.
    """
    p, wt = roots_legendre(order)
    p, wt = (p+1)/2, wt/2

    def w(x):
        return (1-x)**2/(1+x)**4

    def f(y):
        k = min(1., t/(2*y))
        x = k*p
        lo = k*np.dot(wt, x*x*w(x)*w(x*y))*(y/t)**3
        l = -log(k)
        x = np.exp(-l*p)
        hi = l*np.dot(wt, w(x)*w(x*y))/8
        return w(y)*(lo+hi)/(64*3)

    # Log y on the upper interval resolves the very small end of the cut.
    lower = (t/2)*quad(lambda v: f(v*t/2), 0., 1., epsabs=1.e-14)[0]
    upper = quad(lambda u: exp(-u)*f(exp(-u)), 0., log(2/t),
                 epsabs=1.e-14, epsrel=1.e-11)[0]
    return lower+upper


class Light(TestCase):
    def test_order_and_exponents(self):
        cnt = 0
        for family in ("U", "SU", "SO", "USp"):
            for c in range(1, 17):
                for f in range(c, 4*c+6):
                    try:
                        m = Model(family, c, f)
                    except ValueError:
                        continue
                    rows = list(strata(m))
                    self.assertEqual(rows[0]["first"], 1)
                    self.assertEqual(rows[-1]["last"], m.d)
                    for idx, row in enumerate(rows):
                        i = row["j"]
                        if idx:
                            self.assertEqual(row["first"], rows[idx-1]["last"]+1)
                        self.assertEqual(row["last"]-row["first"]+1,
                                         m.beta*(i-1)+{1: 0, 2: 1, 4: 3}[m.beta])
                        end = m.c-m.critical
                        self.assertLessEqual(len(row["argmin"]), 2)
                        self.assertTrue(set(row["argmin"]) <= {i, end})
                        if row["log"]:
                            self.assertEqual(row["argmin"], [i, end])
                        if row["second"]:
                            self.assertGreater(row["second"], 1)
                        cnt += 1
        print("checked", cnt, "ordered blocks")
        self.assertEqual(next(strata(Model("SU", 3, 5)))["second"], 10)
        self.assertTrue(next(strata(Model("U", 4, 6)))["log"])
        self.assertTrue(next(strata(Model("U", 3, 5)))["log"])

    def test_subset_costs(self):
        # Exact minimum in (11) across all subset sizes and possible affine
        # intersections with the two endpoint lines.
        for kind, c, f in (("SU", 3, 5), ("U", 3, 5), ("SU", 5, 8), ("U", 7, 11),
                           ("SO", 8, 11), ("USp", 4, 14), ("SU", 6, 18)):
            m = Model(kind, c, f)
            for row in strata(m):
                j, a, b = row["j"], row["C"], row["last"]
                if j == c:
                    continue
                eind = m.n-3*m.d
                z0 = F(a-eind, 2*(m.d-b))
                for z in {F(0), F(1), max(z0, F(0)), F(1, 2)}:
                    base = min(a+2*z*b, eind+2*z*m.d)
                    for i in range(j, c+1):
                        for h in range(b, m.d+1):
                            cost = m.power(i)-2*min(h, m.lie_dim(i))+2*z*h
                            self.assertGreaterEqual(cost, base)
                            if cost == base:
                                self.assertIn(i, [j, c])
                                if i == c:
                                    self.assertEqual(h, m.d)
                                if i == j and z > 0:
                                    self.assertEqual(h, b)

    def test_schur(self):
        for kind, c, f in (("SU", 6, 10), ("O", 7, 10), ("U", 4, 9), ("USp", 3, 12)):
            m = Model(kind, c, f)
            for row in strata(m):
                j, h = row["j"], row["last"]
                v = np.linspace(.4, 1.7, j)
                w = np.linspace(1.1, 1.8, c-j)
                masses = m.masses(np.r_[np.zeros(j), w])
                self.assertEqual(np.count_nonzero(abs(masses) < 1.e-12), h)
                sub = Model(kind, j, f)
                low = sub.masses(v)
                t = 2.e-7
                mixed = m.masses(np.r_[t*v, w])
                np.testing.assert_allclose(mixed[:h]/t, low, rtol=2.e-6)
                np.testing.assert_allclose(mixed[h:], masses[h:], atol=1.e-6)

    def test_first_integral(self):
        # All-root laws must reproduce the Gamma cdf at zero.
        for kind, c, f in (("SU", 2, 3), ("SU", 2, 7), ("USp", 1, 6),
                           ("SO", 2, 2), ("O", 2, 9), ("U", 1, 6)):
            m = Model(kind, c, f)
            a, d = m.n-m.d, m.d
            t, w = roots_legendre(32)
            x, w = (t+1)/2, w/2
            if m.special:
                # Variables v1+v2<=1, y=v1/(v1+v2), z=h/v1.
                y, z = x[:, None]/2, t[None, :]
                f0 = (1-2*y)**2*y*((y*y*(1-z*z))*((1-y)**2-z*z*y*y))**(f-c)
                ref = w@f0@w/a
            elif m.beta == 1:
                ref = 2**a/(2*a)*w@((1-x)*(x/2*(1-x/2))**m.a)
            else:
                ref = np.dot(w, x**m.a)/(2 if m.paired else 1)**a
            self.assertAlmostEqual(float(lv["first_integral"](m))/ref, 1., places=11)
            radial = (16*pi*pi/d)**(a/3)*gamma(1+a/3)*ref
            logj = run_path(str(here/"check_squark_ratios.py"))["quadrature"](m, 32)[0]
            self.assertAlmostEqual(logj, m.log_volume+log(radial), places=10)
        self.assertEqual(lv["first_integral"](Model("SU", 3, 5)), F(1, 655200))

    def test_tied_logarithm(self):
        # U(3), f=5: I_11[Pi^-2]=1/96. At (0,w,1) the residual determinant
        # is 4*w^3*(1+w)^2. The angular integral is 1/96.
        a = u3_log_term(exp(-20))
        b = u3_log_term(exp(-26))
        slope = (b-a)/6
        self.assertLess(abs(slope*96**2-1), 3.e-6)
        print("U(3) log coefficient times 96^2", slope*96**2)

    def test_grid_transition(self):
        lim = lv["transition"]
        logc = lv["heat_constant"]()
        self.assertAlmostEqual(logc, volume["heat_constant"](), places=11)
        for a, m in [(3, 1), (13, 3), (5, 1), (9, 3)]:
            x0 = 1.e-6
            t = lim(a, m, x0, 28)
            self.assertLess(abs(t*(exp(logc)*x0)**(2*m)*(a-2*m)/a-1), 2.e-6)
            values = [lim(a, m, g, 36) for g in (.25, 1., 10., 100.)]
            self.assertTrue(all(v > z > 1 for v, z in zip(values, values[1:])))
        x, w = roots_legendre(28)
        x, w = (x+1)/2, w/2
        for a, m, g in [(13, 3, 1.), (3, 1, 5.), (9, 3, 7.)]:
            target = lim(a, m, g)
            errors = []
            for side in (16, 32, 64):
                p = volume["box"]["Product"](side)
                v = g*x
                logf = np.array([p.log(y/side**2) for y in v])
                lp = logf-2*(np.log(v)+p.log_constant())
                val = a*np.dot(w, x**(a-1)*np.exp(m*lp))
                errors.append(abs(val/target-1))
            self.assertLess(errors[-1], .01)
            self.assertLess(errors[-1], errors[0])
            print("alpha, multiplicity, U*t", a, m, g, "grid errors", np.array(errors))


if __name__ == "__main__":
    main()
