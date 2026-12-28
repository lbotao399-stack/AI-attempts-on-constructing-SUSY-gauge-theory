"""Finite periodic/AP determinant factors and an independent U(1) radial test.

Numbers here are floating point. The inequalities are derived in the notes.
"""
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, pi

import numpy as np
from numpy.polynomial import polynomial as polynomial
from pathlib import Path
from runpy import run_path
from scipy.integrate import quad
from scipy.special import erf, gamma, gammainc

match = run_path(str(Path(__file__).with_name("sqcd_matching.py")))


@cache
def grid(side, ap):
    """Sorted positive absolute momenta with permutation and sign multiplicities."""
    if side < 2 or side % 2 or not isinstance(side, int):
        raise ValueError("expected an even integer side >=2")
    q = np.array(list(combinations_with_replacement(
        range(side//2+1-int(ap)), 4)), dtype=np.int64)
    if not ap:
        q = q[1:]
    # Index into the number of repeated permutations by integer run lengths.
    eq = (q[:, 1:] == q[:, :-1]) @ np.array([1, 2, 4])
    m = np.array([24, 12, 12, 4, 12, 6, 4, 1])[eq]
    if ap:
        m *= 16
    else:
        m *= 2**np.sum((q > 0) & (q < side//2), axis=1)
    if m.sum() != side**4-int(not ap):
        raise ArithmeticError("grid multiplicities")
    p = (2*q+int(ap))*(pi/side)
    b, f, k = match["symbols"](p)
    return m, b, f, k


@cache
def prescription(filtered):
    i, j = match["coefficients"](36)
    a = match["matched"](36)[0] if filtered else 0.
    return a, 0. if filtered else i[0], polynomial.polyval(a, j)


class Product:
    """See Eq. (1) of sqcd_limits.md. Finite large-volume cancellations cost digits."""
    def __init__(self, side, filtered=False):
        self.side = side
        a, self.i1, self.i2 = prescription(filtered)
        self.m, self.b, _, self.k = grid(side, False)
        self.n, self.bp, f, self.kp = grid(side, True)
        self.x = f*(1+a*self.kp**2)**2

    def log(self, x):
        if x < 0 or not np.isfinite(x):
            raise ValueError("nonnegative mass square required")
        return float(self.side**4*x*(2*self.i1-self.i2*x)
                     + 2*np.sum(self.n*np.log1p(x*self.x))
                     - 2*np.sum(self.m*np.log1p(x*self.b)))

    def log_constant(self):
        """log(det' K_per / det K_AP / N^2)."""
        return float(np.sum(self.m*np.log(self.k))
                     - np.sum(self.n*np.log(self.kp))-2*np.log(self.side))

    def grid_log(self, x):
        """Log ratio with the fermion symbol replaced by the scalar one."""
        return float(np.sum(self.n*np.log1p(x*self.bp))
                     - np.sum(self.m*np.log1p(x*self.b)))


def sphere(real_dim):
    return 2*pi**(real_dim/2)/gamma(real_dim/2)


def abelian_asymptotic(product, f):
    """Predicted leading coefficient of the smoothed U(1) integral, without g or log."""
    v = product.side**4
    if f == 1:
        return .5*sphere(4)*(2*pi/v)**2
    prefactor = (2*pi/v)**2*np.sqrt(pi/v)*sphere(2*f)**2/4**f
    result, error = quad(lambda x: x**(2*f-4)*np.exp(product.log(x)),
                         0, np.inf, epsrel=2.e-11, epsabs=1.e-13)
    if error > 1.e-8*result:
        raise ArithmeticError("asymptotic quadrature")
    return prefactor*result


def abelian_exact(product, f, g, power=0):
    """Positive smoothed integral by direct radial reduction. Divide by g^4 or g^5.

    power weights by (log ||z/g|| / log(1/g))**power.
    This exercises the zero-mode integral and is not lattice quadrature.
    """
    if f < 1 or g <= 0 or g >= 1:
        raise ValueError("f>=1 and 0<g<1 required")
    v = product.side**4

    def inner(t):
        # Integral of (1-u^2)^(f-1) exp(-a*u^2) for -1<u<1.
        a = v*(t/g)**2/4
        if f == 1:
            return np.sqrt(pi/a)*erf(np.sqrt(a))
        if a < 1:
            return 2*quad(lambda u: (1-u*u)**(f-1)*np.exp(-a*u*u),
                          0, 1, epsabs=1.e-14, epsrel=1.e-13)[0]
        acc = 0.
        for j in range(f):
            b = factorial(f-1)//(factorial(j)*factorial(f-1-j))
            acc += b*(-1)**j*gammainc(j+.5, a)*gamma(j+.5)/a**(j+.5)
        return acc

    def radial(u):
        t = np.exp(u)
        x = np.exp(product.log(t))*t**(2*f)*inner(t)
        x /= (1+v*t/(2*g*g))**2*g**(4+int(f > 1))
        return x*(1+u/(2*np.log(1/g)))**power

    cuts = [2*np.log(g)-32, 2*np.log(g), np.log(g), 0., np.log(128.)]
    value = sum(quad(radial, left, right, epsrel=2.e-10, epsabs=1.e-14)[0]
                for left, right in zip(cuts, cuts[1:]))
    return value*pi**2*sphere(2*f)**2/(2*4**f)


if __name__ == "__main__":
    for vertex in (False, True):
        det = Product(2, filtered=vertex)
        for f in (1, 2, 3):
            coef = abelian_asymptotic(det, f)
            s = [abelian_exact(det, f, g)/coef for g in (1.e-3, 1.e-6, 1.e-9)]
            if f == 1:
                s = np.diff(s)/np.log(1.e3)
            print("range two" if vertex else "original",
                  f"f={f}, coefficient={coef:.11g}, ratios={np.array(s)}")
