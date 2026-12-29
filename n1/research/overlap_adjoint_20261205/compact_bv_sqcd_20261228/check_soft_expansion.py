"""Integrals with known Mellin poles in soft_expansion.md."""
from math import atan, erfc, exp, gamma, log, pi, sqrt
from unittest import TestCase, main

from scipy.integrate import quad


def integral(f, upper):
    return quad(f, 0., upper, epsabs=1.e-12, epsrel=1.e-12)[0]


class Soft(TestCase):
    def test_mellin_sign_and_three_poles(self):
        # K = xy, 0<x,y<1, P = 0 and radial alpha = 1. The Mellin factor
        # Gamma(s) Gamma(1-s)/(1-s)^2 has a triple pole at 1.
        for t in (.1, .05, .02, .01):
            exact = integral(lambda x: integral(lambda y: 1/(t+x*y), 1), 1)
            asym = .5*log(t)**2+pi*pi/6
            # Rightward contour shift gives MINUS each residue.
            self.assertLessEqual(abs(exact-asym), t)
            for j in range(1, 6):
                asym += (-t)**j/j**2
                self.assertLess(abs(exact-asym), t**(j+1)/(j+1)**2+1.e-13)

    def test_mixed_quadratic_and_quartic(self):
        # F=x^2, h in [0,1], X=F. At radial alpha=1 and angular x
        # in [0,1], the leading pole is s=1/2. Integrate u first for
        # h=1 and use the incomplete gamma for the other values.
        for h in (0, .4, .9, 1):
            for t in (.1, .03, .01, .003, .001):
                for strength in (0, log(1/t), t**(-.2)):
                    def weight(w):
                        return exp(-(1-h*h)*w**4-(h+strength)*w*w)
                    limit = sqrt(pi)*integral(weight, 12)
                    actual = sqrt(pi)*integral(lambda w: weight(w)*erfc(sqrt(t)*w), 12)
                    first = -2*integral(lambda w: w*weight(w), 12)
                    self.assertLessEqual(abs(actual-limit), sqrt(t)*abs(first)+1.e-13)
                    self.assertLessEqual(abs(actual-limit-first*sqrt(t)), 2*t**1.5)
                    if h == 1:
                        self.assertAlmostEqual(actual,
                                               atan(sqrt((1+strength)/t))/sqrt(1+strength))
                        self.assertAlmostEqual(limit, pi/(2*sqrt(1+strength)))
                    if h == strength == 0:
                        self.assertAlmostEqual(limit, sqrt(pi)*gamma(.25)/4)

    def test_orbit_scaling_and_derivatives(self):
        # Neutral n-complex-dimensional free scalar on a finite connected
        # graph. One zero eigenvalue per column gives t^{-n}, and all
        # positive eigenvalues supply a regular Taylor expansion.
        import numpy as np
        for length in (2, 3, 4):
            k = 4*np.sin(pi*np.arange(length)/length)**2
            spectrum = k[:, None]+k[None, :]
            nonzero = spectrum.ravel()[1:]
            for n in (1, 2, 4):
                for t in (.001, .0001):
                    ratio = np.prod((nonzero/(nonzero+t))**n)
                    slope = -n*t*sum(1/nonzero)
                    derivative = -n*ratio*t*sum(1/(nonzero+t))
                    self.assertLess(abs(ratio-1-slope), slope**2)
                    self.assertLess(abs(derivative-slope), 2*slope**2)


if __name__ == "__main__":
    main()
