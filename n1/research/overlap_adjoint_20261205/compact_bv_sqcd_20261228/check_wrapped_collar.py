"""Independent compact and Euclidean integrals on SU(2) x U(1).

SU(2) has the unit-three-sphere metric and U(1) period 2 pi in this check.
The cap couples the two radii. It is not radial on the direct sum.
"""
from functools import lru_cache
from unittest import TestCase, main

import numpy as np
from scipy.special import roots_legendre

radius = .53
volume = (2*np.pi**2)*(2*np.pi)
integral = 4*np.pi/volume


@lru_cache(None)
def grid(n):
    x, w = roots_legendre(n)
    r = (1+x)*radius/2
    z = x*radius
    weights = (w*radius/2)[:, None, None]*(w*radius)[None, :, None]*(w/2)[None, None, :]
    return r[:, None, None], z[None, :, None], x[None, None, :], weights


def j(t):
    return np.sinc(t/np.pi)


def cap(r, z):
    x = ((r/radius)**2+1.67*(z/radius)**2)
    y = 2*(1-np.cos(r)*np.cos(z))/.43**2
    return np.exp(2-1/np.maximum(1-x, 1.e-10)-.63/np.maximum(1-y, 1.e-10))


def convolution(a, b, n=68):
    r, z, c, w = grid(n)
    t = np.arccos(np.clip(np.cos(a)*np.cos(r)+np.sin(a)*np.sin(r)*c, -1, 1))
    R = np.sqrt(np.maximum(r*r+a*a-2*r*a*c, 0.))
    f0 = cap(r, z)
    compact = np.sum(w*np.sin(r)**2*f0*cap(t, z-b))
    ordinary = np.sum(w*r*r*f0*j(r)*j(R)*cap(R, z-b))
    wrong = np.sum(w*r*r*f0*cap(R, z-b))
    return integral*np.array([compact, ordinary/j(a), wrong])


class Wrapped(TestCase):
    def test_both_convolutions(self):
        for a, b in [(0., 0.), (.23, 0.), (.07, -.16), (.35, .11), (.42, -.2)]:
            x, y, wrong = convolution(a, b)
            self.assertLess(abs(x-y), 3.e-6*x)
            self.assertGreater(abs(x-wrong), 1.e-4*x)
            x1, y1, _ = convolution(a, b, 91)
            self.assertLess(abs(x1-y1), 2.e-7*x1)
            self.assertLess(abs(x1-x), 7.e-6*x)

    def test_character_square(self):
        # dX dY in R^3 and the central coordinate. In SU(2) the highest
        # weight l shifts to l+1. Test the scalar normalization before squaring.
        r, z, _, w = grid(92)
        w = w.sum(axis=2, keepdims=True)
        for l, n in [(0, 0), (2, 5), (9, 12), (13, 7)]:
            phase = np.cos(n*z)
            char = np.sin((l+1)*r)/np.sin(r)
            a = integral*np.sum(w*cap(r, z)*phase*np.sin(r)**2*char/(l+1))
            b = integral*np.sum(w*r*r*j(r)*cap(r, z)*phase*j((l+1)*r))
            self.assertAlmostEqual(a, b, places=16)
            self.assertGreater(a*a, 0.)

    def test_restricted_log_hessian(self):
        # Positive part of the log Hessian of w can only come from -log j.
        # Test along a noncoordinate line in the torus.
        u = np.linspace(-.54, .54, 25)
        v = [convolution(.88*x, .31*x, n=54)[1]*j(.88*x) for x in u]
        self.assertLess(np.max(np.diff(np.log(v), n=2)), -.02)
        self.assertLess(np.max(np.diff(-np.log(j(.88*u)), n=2))/(u[1]-u[0])**2, 1.)


if __name__ == "__main__":
    main()
