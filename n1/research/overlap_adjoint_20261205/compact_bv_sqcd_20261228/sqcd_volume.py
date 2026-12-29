"""Checks of heat constants, finite parts and finite U(1) product measures.

Evaluations in floating point support the identities of sqcd_volume.md.
Use the analytic estimates there for asymptotics.
"""
from itertools import combinations_with_replacement
from math import exp, log, pi
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre

box = run_path(str(Path(__file__).with_name("sqcd_limits.py")))
match = box["match"]
A = 3/(64*pi**2)


def heat_constant():
    """Compute log c by the continuum heat integral. Switch by Poisson summation."""
    def integrand(t):
        if t < 1/(4*pi):
            e = sum(exp(-j*j/(4*t)) for j in range(2, 20, 2))
            o = sum(exp(-j*j/(4*t)) for j in range(1, 20, 2))
            x, y = 1+2*e, 2*o
            h = 8*x*y*(x*x+y*y)/(4*pi*t)**2
            return (h+np.expm1(-t))/t
        z = exp(-4*pi*pi*t)
        a = 2*sum(z**(j*j) for j in range(1, 11))
        b = 2*sum(z**((j+.5)**2) for j in range(10))
        return (np.expm1(4*np.log1p(a))-b**4+exp(-t))/t
    pivot = 1/(4*pi)
    return -sum(quad(integrand, l, r, epsabs=1.e-13, epsrel=1.e-13)[0]
                for l, r in ((0., pivot), (pivot, 1.), (1., np.inf)))


def finite_parts(n=24):
    """Integrate Eq. (4) after subtracting the homogeneous term along each ray."""
    x, w = roots_legendre(n)
    x, w = (x+1)/2, w/2
    a, b, c = indices = np.array(list(combinations_with_replacement(range(n), 3))).T
    m = np.where(a == c, 1, np.where((a == b) | (b == c), 3, 6))
    weight = w[indices].prod(axis=0)*m
    sq = x[indices]**2
    r2 = 1+sq.sum(axis=0)
    delta = (2-(1+(sq*sq).sum(axis=0))/r2**2)/4
    lead = 8*delta/(pi**4*r2**2)
    # Along p = s*pi*(1,x1,x2,x3), the spherical cutoff ends at s = 1/(pi*sqrt(r2)).
    value = (weight*lead*np.log(pi*np.sqrt(r2))).sum()+np.zeros(2)
    alpha = np.array([0, box["prescription"](True)[0]])[:, None]
    for s, wt, (dv, k, df) in zip(x, w, match["nodes"](n), strict=True):
        v = 1/k-df
        z = alpha*k*k
        diff = df-v*z*(2+z)
        xx = v*(1+z)**2
        sub = 2/3*diff*(k**-2+xx/k+xx**2)
        value += np.sum(sub*dv-weight*lead*wt/s, axis=1)
    return (weight*lead).sum()/2, value


def radial_moments(side, f=2, filtered=False, order=100):
    """Moments of T for U(1), f>=2, from finite product weights and cone area."""
    if f < 2:
        raise ValueError("use at least two pairs")
    p = box["Product"](side, filtered)
    rho2 = side**(-4/3)*log(side)**(-1/3)
    t, w = roots_legendre(order)
    # Integrate lambda=||Z||^2 via lambda=5(1+t)/(1-t).
    lam = 5*(1+t)/(1-t)
    target = lam**3/(16*pi**2)
    a = np.array([p.log(rho2*k) for k in lam])
    a += np.log(10*w/(1-t)**2)+(2*f-4)*np.log(lam)
    r = np.exp(a-a.max())
    return np.array([np.sum(r*target**j)/r.sum() for j in (1, 2)])


if __name__ == "__main__":
    print(f"log c from the heat integral: {heat_constant():.12g}")
    a, b = finite_parts()
    print(f"A={a:.12g}, b_0={b[0]:.12g}, b_alpha={b[1]:.12g}")
    print("U(1), two pairs, moment 1, moment 2. The limiting values are 1 and 2.")
    for side in (8, 16, 24, 32, 48, 64):
        print(f"side {side:>2}   original {radial_moments(side)}"
              f"   filtered {radial_moments(side, filtered=True)}")
