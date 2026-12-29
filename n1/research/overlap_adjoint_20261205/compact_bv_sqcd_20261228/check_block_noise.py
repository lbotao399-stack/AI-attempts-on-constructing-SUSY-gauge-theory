"""Independent Weyl integrals and exact checks on Wilson block noise."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import unittest
import numpy as np
from scipy.special import ive

api = run_path(str(Path(__file__).with_name("block_noise.py")))
enclosure = api["enclosure"]


class Multipliers(unittest.TestCase):
    def test_analytic_rank_one(self):
        # SU(2) under the normalized Haar law. I_{a+1}(lambda)/I_1(lambda).
        for a in range(9):
            for lam in (F(1, 4), F(1), F(7, 2), F(11)):
                e = enclosure("A1", [(1,)], (a,), lam, 45)
                self.assertEqual(e.first_power, a)
                coeff = ive(a+1, float(lam))/ive(1, float(lam))
                self.assertLessEqual(float(e.low), coeff+3e-15)
                self.assertLessEqual(coeff-3e-15, float(e.high))
                self.assertLess(e.high-e.low, F(1, 10**5))
                if a > 0:
                    self.assertGreater(e.low, 0)
                    self.assertLess(e.high, 1)

    def test_haar_torus(self):
        # SU(3) Weyl integral over two torus angles, independent of the Adams recursion.
        t = 2j*np.pi*np.arange(80)/80
        u, v, w = np.exp(t[:, None]), np.exp(t[None, :]), np.exp(-t[:, None]-t[None, :])
        chi = u+v+w
        vand = np.abs((u-v)*(w-v)*(u-w))**2
        self.assertAlmostEqual(np.mean(vand), 6, places=13)
        for s in (F(1, 2), F(1), F(2)):
            prob = vand*np.exp(float(s)/3*chi.real)
            for t, val in [((1, 0), chi/3), ((1, 1), (abs(chi)**2-1)/8),
                           ((2, 0), (chi**2-chi.conj())/6)]:
                e = enclosure("A2", [(1, 0)], t, s, 19)
                coeff = (prob*val).sum()/prob.sum()
                self.assertLess(abs(coeff.imag), 3e-15)
                self.assertLessEqual(float(e.low), coeff.real+3e-15)
                self.assertLessEqual(coeff.real-3e-15, float(e.high))
                self.assertLess(e.high-e.low, F(1, 10**11))

    def test_center_and_products(self):
        for typ, links, target in [("A2", [(1, 1)], (1, 0)), ("A1", [(2,)], (1,)),
                                   ("D4", [(1, 0, 0, 0)], (0, 0, 0, 1))]:
            e = enclosure(typ, links, target, 1, 5)
            self.assertEqual((e.low, e.high, e.first_power), (0, 0, None))
        spin8 = [(1, 0, 0, 0), (0, 0, 1, 0)]
        e = enclosure("D4", spin8, (0, 0, 0, 1), F(2, 3), 5)
        self.assertGreater(e.low, 0)
        self.assertEqual(e.first_power, 2)
        for t in [(0, 1), (1, 0), (2, 1), (0, 0)]:
            a = enclosure("A2", [(1, 0)], t, 1, 10)
            b = enclosure("A2", [(1, 0), (0, 1)], t, 1, 10)
            self.assertEqual((a.low, a.high), (b.low, b.high))
        self.assertEqual(enclosure("A2", [(1, 0)], (0, 1), 0, 0).high, 0)
        self.assertRaises(ValueError, enclosure, "A1", [(1,)], (0,), 3, 1)

    def test_reported_intervals(self):
        for typ, src, target, digits in [
                ("A1", (1,), (2,), 39225104519), ("A2", (1, 0), (1, 0), 60126554833),
                ("A2", (1, 0), (1, 1), 3852148863), ("G2", (1, 0), (0, 1), 801973987)]:
            e = enclosure(typ, [src], target, 1, 17 if typ != "G2" else 16)
            self.assertLessEqual(F(digits, 10**12), e.low)
            self.assertLessEqual(e.high, F(digits+1, 10**12))
            lo, hi = api["decimal_interval"](e.low, e.high)
            self.assertEqual((F(lo), F(hi)), (F(digits, 10**12), F(digits+1, 10**12)))

    def test_diffusion_scaling(self):
        # Orthonormal basis i*sigma for the reading metric gives c2=a*(a+2).
        for a in range(1, 6):
            for t in (0.05, 0.2, 1.0):
                exact = np.exp(-t*a*(a+2)/2)
                errors = []
                for lam in (2000., 8000., 32000.):
                    multiplier = ive(a+1, lam)/ive(1, lam)
                    errors.append(abs(multiplier**round(t*lam)-exact))
                self.assertLess(errors[-1], 1.1e-5)
                self.assertLess(errors[-1], 0.1*errors[0])


if __name__ == "__main__":
    unittest.main()
