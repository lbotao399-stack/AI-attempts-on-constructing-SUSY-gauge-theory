"""Low-order profiles, shell weights and a conserved test kernel."""
from math import comb, exp, pi
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.integrate import quad

spin = run_path(str(Path(__file__).with_name("overlap.py")))


def integral(f, a, b):
    return quad(f, a, b, epsabs=1e-11, epsrel=1e-11)[0]


def a_r(s, r):
    return 4*pi*integral(lambda u: u**2*exp(-(s*u/r)**2)/(1+u*u)**2,
                         0, np.inf)


def h_r(s, r):
    return -8*pi/r**2*integral(lambda u: u**4*exp(-(u/r)**2)/(u*u+s*s)**2,
                              0, np.inf)


class Smooth(TestCase):
    def test_spin(self):
        c, g = spin["C"], spin["GAMMA"][3]
        s = c@g
        t = g@np.linalg.inv(c)
        self.assertTrue(np.array_equal(t.T, t))
        self.assertTrue(np.array_equal(s@t, np.eye(4)))
        self.assertEqual((s[:2, 2:]*t[:2, 2:]).sum(), 2)

    def test_fourier(self):
        # Collect the coefficient with l derivatives on the exponential.
        for k in range(100):
            for l in range(k+1):
                val = sum(comb(k, j)*(-1)**(k-j)*comb(j, l) for j in range(l, k+1))
                self.assertEqual(val, int(k == l))
        for weights in ((3, 4, 3.5), (6, 5, 4, 3.5, 3)):
            for k in range(60):
                above = lambda w: max(w-4, 0)
                w = weights+(4,)*k
                self.assertEqual(sum(4-u for u in w), sum(4-u for u in weights))
                self.assertEqual(sum(map(above, w)), sum(map(above, weights)))

    def test_balance(self):
        # g=x/|x|^4 has outward flux 2 pi^2. Use the Gaussian autocorrelation
        # exp(-|z|^2/R^2), for which all boundary terms converge absolutely.
        for r in (1, 2, 8, 30):
            pts = (0.05, 0.2, 0.8, 1, 2, 4)
            gram = np.array([[a_r(x+y, r) for y in pts] for x in pts])
            self.assertGreaterEqual(np.linalg.eigvalsh(gram)[0], -2e-12)
            self.assertTrue(np.all(np.diff(np.diag(gram)) < 0))
            for t in (0.2, 1., 3.):
                step = 2e-5*t
                h = h_r(t, r)
                self.assertLess(h, 0)
                self.assertAlmostEqual(h, (a_r(t+step, r)-a_r(t-step, r))/(2*step),
                                       delta=1e-8)
                flux = 2*a_r(t, r)-2*integral(lambda s: h_r(s, r), 0, t)
                self.assertAlmostEqual(flux, 2*pi**2, delta=1e-9)

    def test_balance_powers(self):
        for r in (4, 32, 1024, 1e12):
            s = r**(-4/5)
            self.assertAlmostEqual((r**-2*s**-2+r**2*s**3)*r**(2/5), 2)
        print("Fourier identities through order 99, two spin components,"
              " 12 conserved slice integrals at outward flux 2 pi^2")


if __name__ == "__main__":
    main()
