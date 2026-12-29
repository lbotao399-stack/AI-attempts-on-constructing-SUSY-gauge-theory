"""Positive quadrature for the two reduced SQCD examples in coupled_box.md.

Run e.g. python3 -I -B -W error coupled.py SU2 1 --rho 1 --order 20.
rho is alpha + |m|^2 in (9). This is a calculator for the proved limiting
integrals, not a simulation of the finite interacting lattice.
"""
import argparse
import json
import math

import numpy as np
from scipy.special import gammaln, hyp1f1, roots_legendre


def nodes(order, stop):
    """Gauss-Legendre on successive intervals, with a finite tail cutoff."""
    abscissa, weights = roots_legendre(order)
    x, w = [], []
    end = 0.
    while end < stop:
        start = end
        end = min(max(.03125, 2*end), stop)
        x.append(start+(end-start)*(1+abscissa)/2)
        w.append((end-start)*weights/2)
    return np.concatenate(x), np.concatenate(w)


def angle(a, b, s):
    """E exp(-s U) and E[U exp(-s U)] for Beta(a,b)."""
    return hyp1f1(a, a+b, -s), a/(a+b)*hyp1f1(a+1, a+b+1, -s)


def _abelian(f, rho, order):
    q2 = .5
    if f == 1:
        return 2*np.pi**2/q2**2*np.array([1., 0., 0., 2., 0.])
    x, weights = nodes(order, (2*f+100)/rho)
    m, first = angle(.5, f, q2*x*x/2)
    w = (weights*np.pi**2/q2**2
         * np.exp((2*f-3)*np.log(x)-rho*x-gammaln(2*f)))
    mass = w@m
    return np.array([mass, w@(x*m), 0., 2*mass, w@(q2*x*x*first)])


def _su2(f, rho, order):
    # p=v*s, q=2*v*(1-s), u=(1+x)*v. The exponent then has uniform
    # decay in u, even for high flavors or small positive rho. The 2-D
    # kernel at each x uses only the first conditional moment of r.
    xvals, wx = nodes(order, (4*f+110)/rho)
    m, first = angle(1.5, 2*f-1, xvals*xvals/8)
    u, wu = nodes(order, 192.)
    s, ws = roots_legendre(order)
    s = .5*(1+s)
    weights = wu[:, None]*ws[None, :]/2
    out = np.zeros(5)
    chunk = max(1, 300_000//weights.size)
    for offset in range(0, len(xvals), chunk):
        piece = slice(offset, offset+chunk)
        xv, avg = xvals[piece], m[piece]
        x = xv[:, None, None]
        v = u[:, None]/(1+x)
        h, q = v+x/4, 2*v*(1-s)
        h0, l0 = v**2*(4-s*s), (4-s)*v*x/4
        base = weights*2*v/(1+x)*np.exp(-h0/2-l0)
        r_mass = base*q*(q/h**2+2/h**3)
        r_moment = base*q*(2*q/h**3+6/h**4)
        scale = (4*np.pi**6)*wx[piece]*np.exp((4*f-1)*np.log(xv)-rho*xv
                                               -gammaln(4*f))

        def integrate(a):
            return np.sum(a, axis=(1, 2))*scale

        z = integrate(r_mass)
        out += np.array([z@avg, (z*xv)@avg, integrate(r_mass*h0+2*v*r_moment)@avg,
                         integrate(r_mass*l0+r_moment*x/4)@avg,
                         (z*xv*xv)@first[piece]/4])
    return out


def calculate(group, flavors, rho=1., order=18):
    """Mass and the four means in (9) with two signed residuals."""
    if not isinstance(flavors, int) or flavors < 1:
        raise ValueError("the number of pairs must be a positive integer")
    if not math.isfinite(rho) or rho <= 0:
        raise ValueError("rho must be positive and finite")
    if not isinstance(order, int) or order < 2:
        raise ValueError("order must be an integer >= 2")
    if group not in ("SU2", "U1"):
        raise ValueError("use SU2 or U1")
    if not math.isfinite((4*flavors+110)/rho):
        raise ValueError("rho outside the floating-point range of the quadrature")
    integral, n, d = ((_su2, 4*flavors, 3) if group == "SU2"
                      else (_abelian, 2*flavors, 1))
    values = integral(flavors, rho, order)
    if not np.all(np.isfinite(values)) or values[0] <= 0:
        raise ArithmeticError("use less extreme parameters or higher precision")
    mass = float(values[0])
    x, h, l, dterm = (float(y) for y in values[1:]/mass)
    return dict(J_c=mass, X=x, H=h, L=l, D=dterm, gauge_error=h+l-2*d,
                scalar_error=l+rho*x+dterm-n)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("group", choices=("SU2", "U1"))
    p.add_argument("flavors", type=int)
    p.add_argument("--rho", type=float, default=1.)
    p.add_argument("--order", type=int, default=18)
    args = p.parse_args()
    first = calculate(**vars(args))
    args.order *= 2
    second = calculate(**vars(args))
    estimate = max(abs(first[key]-second[key])/max(1., abs(second[key]))
                   for key in ("J_c", "X", "H", "L", "D"))
    print(json.dumps(dict(order=args.order, means_and_mass=second,
                          difference_on_doubling=estimate), indent=2))


if __name__ == "__main__":
    main()
