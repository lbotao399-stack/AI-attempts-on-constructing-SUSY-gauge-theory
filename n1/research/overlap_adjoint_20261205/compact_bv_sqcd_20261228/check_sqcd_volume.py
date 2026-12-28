"""Large-box coefficient and grid checks for sqcd_volume.md."""
from math import log, pi
from pathlib import Path
from runpy import run_path
import unittest
import numpy as np
from mpmath import zeta

a = run_path(str(Path(__file__).resolve().with_name("sqcd_volume.py")))
product = a["box"]["Product"]


class Volume(unittest.TestCase):
    def test_heat(self):
        exact = -log(2*pi)-10*log(2)/3-12*float(zeta(-1, derivative=1))
        self.assertAlmostEqual(exact, a["heat_constant"](), places=12)
        for side in (8, 16, 24, 32, 48):
            p = product(side)
            self.assertLess(abs(p.log_constant()-exact), 8/side**2)
            for v in (.01, .25, 2., 30., 100., 500.):
                q = p.grid_log(v/side**2)
                h = q-log(v)-p.log_constant()
                self.assertGreaterEqual(h, -1.e-7)
                if v >= 1:
                    self.assertLess(v*h, 12)
                else:
                    self.assertLess(abs(q), v)

    def test_finite_part(self):
        av, values = a["finite_parts"]()
        a2, values2 = a["finite_parts"](16)
        self.assertAlmostEqual(av, 3/(64*pi**2), places=14)
        self.assertAlmostEqual(av, a2, places=14)
        np.testing.assert_allclose(values, values2, rtol=0, atol=2.e-11)
        np.testing.assert_allclose(values, [.003420716231, -.000028620563],
                                   atol=1.e-12, rtol=0)
        for vx in (0, 1):
            alpha = a["box"]["prescription"](bool(vx))[0]
            errors = []
            for x in (.04, .01, .002):
                r = a["match"]["potential"](x, alpha, n=32)[1]
                errors.append(abs(r/x**3-av*log(1/x)-values[vx]))
            self.assertLess(errors[-1], .00006)
            self.assertLess(errors[2], errors[1])
            self.assertLess(errors[1], errors[0])

    def test_signed_grid_difference(self):
        for side in (8, 16, 32, 48):
            x = 5*side**(-4/3)*log(side)**(-1/3)
            for vx in (False, True):
                p = product(side, vx)
                alpha = a["box"]["prescription"](vx)[0]
                r = a["match"]["potential"](x, alpha, n=28)[1]
                error = p.log(x)+side**4*r-2*p.grid_log(x)
                self.assertLess(abs(error)*side**2, 20)

    def test_abelian(self):
        for vx in (False, True):
            m = a["radial_moments"](32, filtered=vx, order=80)
            n = a["radial_moments"](32, filtered=vx, order=140)
            np.testing.assert_allclose(m, n, rtol=1.e-8, atol=0)
            expected = [1.40240996, 4.66232997] if vx else [1.08787337, 2.80493015]
            np.testing.assert_allclose(m, expected, rtol=1.e-7, atol=0)


if __name__ == "__main__":
    unittest.main()
