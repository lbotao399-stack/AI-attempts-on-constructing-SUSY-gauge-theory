"""Light-vector exponents and the crossover in light_vectors.md.

    python3 -IB light_vectors.py SU 3 5 --gamma 0.25 1 10
    python3 -IB light_vectors.py U 4 6

The argument c counts quaternionic dimensions for USp. f counts pairs for
unitary groups and individual chiral columns otherwise. gamma=U*t in (6).
"""
import argparse
from fractions import Fraction as F
from functools import cache
from math import comb, exp, expm1, factorial, isfinite, log, pi, sqrt
from pathlib import Path
from runpy import run_path

from scipy.integrate import quad
from scipy.special import exp1, roots_legendre

Model = run_path(str(Path(__file__).with_name("squark_spectra.py")))["Model"]


def strata(m):
    """Use 1-based root indices. None means a positive angular lower bound."""
    end = m.c-int(m.critical)
    for i in range(1, m.c+1):
        last = m.lie_dim(i)
        if not last:
            continue
        first = (m.lie_dim(i-1) if i > 1 else 0)+1
        cost = {l: m.power(l)-2*m.lie_dim(l) for l in range(i, end+1)}
        p = min(cost.values()) if cost else None
        minimizers = [l for l, q in cost.items() if q == p]
        yield {"first": first, "last": last, "j": i,
               "alpha": m.power(i), "C": m.power(i)-2*last,
               "fixed": p, "log": len(minimizers) == 2, "argmin": minimizers,
               "second": (F(2*(m.d-last), m.power(i)-2*last-(m.n-3*m.d))
                          if i < end and not m.critical
                          and m.power(i)-2*last > m.n-3*m.d else None)}


def first_integral(m):
    """Exact small-block integral in (5), including the SU shift."""
    a = next(strata(m))["alpha"]
    if m.special:
        r = m.f-m.c
        numerator = sum(comb(r, i)*comb(r, j)*factorial(r+i)*factorial(r+j)
                        *factorial(2+2*r-i-j) for i in range(r+1) for j in range(r+1))
        return F(numerator, 2*factorial(a))
    if m.beta == 1:
        return F(2, a*(m.a+1))
    return F(1, (2**a if m.paired else 1)*a)


def _transform(x):
    """D(x)-E1(x/(4*pi)) with the Poisson series on the short piece."""
    cut = 1/(4*pi)

    def small(t):
        theta = 2*sum(exp(-(r+.5)**2/(4*t)) for r in range(8))/sqrt(4*pi*t)
        return exp(-x*t)*theta**4/t

    def large(t):
        u = 2*sum((-1)**r*exp(-4*pi*pi*t*r*r) for r in range(1, 10))
        return exp(-x*t)*u*(4+u*(6+u*(4+u)))/t

    return (quad(small, 0, cut, epsabs=2.e-13, epsrel=2.e-13)[0]
            +quad(large, cut, 2, epsabs=2.e-13, epsrel=2.e-13)[0])


@cache
def heat_constant():
    """Log c from the x=0 regular part, using E1(z)=-gamma_E-log(z)+O(z)."""
    return .5772156649015328606-log(4*pi)-_transform(0.)


def D(x):
    if not x > 0 or not isfinite(x):
        raise ValueError("finite positive argument required")
    return float(exp1(x/(4*pi)))+_transform(x)


def transition(alpha, mult, gamma, order=64):
    """Quadrature for (15). Moderate arguments and multiplicities only.

    Extract the endpoint power, and integrate the excess over 1.
    This is a numerical illustration, without a rounding certificate.
    """
    if not isfinite(gamma) or gamma <= 0 or alpha <= 2*mult or mult < 1 or order < 2:
        raise ValueError("positive gamma, alpha>2*mult, mult>=1 and order>=2 required")
    x, w = roots_legendre(order)
    value = 0.
    for xi, wi in zip((x+1)/2, w/2, strict=True):
        b = 2*mult*D(gamma*xi)
        if b < 1:
            value += wi*xi**(alpha-1)*expm1(b)
        else:
            value += wi*exp((alpha-1)*log(xi)+b)*(-expm1(-b))
    return 1+alpha*value


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=("U", "SU", "O", "SO", "USp"))
    cli.add_argument("c", type=int)
    cli.add_argument("f", type=int)
    cli.add_argument("--gamma", nargs="+", type=float)
    a = cli.parse_args()
    m = Model(a.kind, a.c, a.f)
    if m.critical and a.gamma:
        cli.error("transition requires n>3d")
    print(m, "n", m.n, "d", m.d)
    for row in strata(m):
        fixed = row["fixed"]
        print(f"roots {row['first']}..{row['last']}, block {row['j']}")
        if not m.critical:
            print("  large box power", row["alpha"], "small block power", row["C"])
        print("  unit section" if m.critical else "  fixed box",
              "positive lower bound" if fixed is None else
              f"power {fixed}" + (" times log" if row["log"] else ""))
        if row["second"]:
            print(f"  second crossover near U^(-{row['second']})")
    if not m.critical:
        b = next(strata(m))
        print("first-block integral", first_integral(m))
        print("curvature-square decay power", 8+2*b["alpha"])
        for g in a.gamma or []:
            print("U*t", g, "ratio", transition(b["alpha"], b["last"], g))


if __name__ == "__main__":
    main()
