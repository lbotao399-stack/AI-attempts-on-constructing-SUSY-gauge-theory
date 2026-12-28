"""Massive singlet channels of higgs_spectra.md, in spacetime units.

  python3 -IB higgs_spectra.py SU 3 5 --energy-square 2 6 10
  python3 -IB higgs_spectra.py USp 1 6 --draws 10000 --seed 33

The infrared powers and ratios of coefficients are analytic. At positive
energy the printed averages use independent samples. A zero sample mean can
simply reflect that the threshold event was not seen. Do not infer a gap.
"""
import argparse
from fractions import Fraction as F
from math import exp, isfinite, lgamma, log, pi, sqrt
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.special import betaln, kv

here = Path(__file__).parent
lv = run_path(str(here/"light_vectors.py"))
sampler = run_path(str(here/"squark_spectra.py"))
LABELS = ("L", "V", "P", "A", "J", "bosons", "top")


def weights(u, x):
    """Unthresholded polarization weights. x=m^2, u=total mass squared."""
    h = u/2-x
    return {"L": h, "V": 4*h*h+2*x*x, "P": 4*(h*h-x*x), "A": 2*x*x,
            "J": 8*x*h, "bosons": 8*h*h, "top": 4*u*h}


def fixed(u, x):
    """All spectral densities per color. x can also be an array."""
    x = np.asarray(x, dtype=float)
    if not isfinite(u) or u <= 0 or not np.isfinite(x).all() or np.any(x < 0):
        raise ValueError("u>0 and x>=0 required")
    # Clip first to avoid counting enormous weights below threshold.
    z = np.minimum(x, u/4)
    factor = np.sqrt(np.maximum(0., 1-4*z/u))/(16*pi*pi)
    return {k: factor*a for k, a in weights(u, z).items()}


def separated(r, x):
    """Position-space Wick computation at positive time separation."""
    if not (r > 0 and x >= 0 and isfinite(r) and isfinite(x)):
        raise ValueError("r>0 and x>=0 required")
    z = r*sqrt(x)
    a, b = ((z**3*kv(1, z)/(4*pi*pi*r**4), z**2*kv(2, z)/(2*pi*pi*r**4))
            if x else (0., 1/(pi*pi*r**4)))
    v, p, d = 6*(b*b+(a+b)**2), 12*b*(a+b), 2*a*a
    bottom = (r*b/2)**2
    return {"L": bottom, "V": v, "P": p, "A": d, "J": 8*x*bottom,
            "bosons": v+p+d, "top": v+p+d+8*x*bottom}


def ratios(alpha):
    """Rational expectations of W(1,z) at z=Beta(alpha,3/2)/4."""
    if not isinstance(alpha, int) or alpha < 1:
        raise ValueError("positive integer exponent required")
    z = F(alpha, 4*alpha+6)
    z2 = z*F(alpha+1, 4*alpha+10)
    h, h2 = F(1, 2)-z, F(1, 4)-z+z2
    return {"L": h, "V": 4*h2+2*z2, "P": 1-4*z, "A": 2*z2,
            "J": 8*(z/2-z2), "bosons": 8*h2, "top": 4*h}


def log_coefficient(key, alpha, ell=1., cstar=1., position=False):
    if not (isfinite(ell) and ell > 0 and isfinite(cstar) and cstar > 0):
        raise ValueError("positive finite length and mass-tail constant required")
    delta = alpha+(1 if key == "L" else 2)
    value = (log(alpha)+log(cstar)+2*alpha*log(ell)-log(16*pi*pi)
             +betaln(alpha, 1.5)-alpha*log(4)+log(float(ratios(alpha)[key])))
    if position:
        value += 2*delta*log(2)-2*log(pi)+lgamma(delta+1)+lgamma(delta+2)
    return value


def one_mass_constant(m):
    """Expected-counting C_* for a group where all roots always agree."""
    row = next(lv["strata"](m))
    if m.critical or row["last"] != m.d:
        raise ValueError("single mass above threshold required")
    a = row["alpha"]/3
    return exp(log(m.d)+a*log(m.d/(16*pi*pi))-lgamma(1+a))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=("U", "SU", "O", "SO", "USp"))
    cli.add_argument("c", type=int)
    cli.add_argument("f", type=int)
    cli.add_argument("--draws", type=int, default=5000)
    cli.add_argument("--ell", type=float, default=1.)
    cli.add_argument("--seed", type=int, default=1262)
    cli.add_argument("--energy-square", type=float, nargs="+", default=[4., 12., 24.])
    a = cli.parse_args()
    m = sampler["Model"](a.kind, a.c, a.f)
    if (m.critical or not a.ell > 0 or not isfinite(a.ell) or a.draws < 2
            or any(x <= 0 or not isfinite(x) for x in a.energy_square)):
        cli.error("need n>3d, finite ell and energy squares >0, draws>=2")
    row = next(lv["strata"](m))
    alpha = row["alpha"]
    coeff = ratios(alpha)
    print(m, "alpha", alpha, "ell", a.ell)
    print("position powers for L and top", 6+2*alpha, 8+2*alpha)
    print("infrared ratio of J to top", coeff["J"]/coeff["top"])
    if row["last"] == m.d:
        print("log coefficient of rho_L at zero",
              log_coefficient("L", alpha, a.ell, one_mass_constant(m)))
    y, _, _ = sampler["sample"](m, a.draws, np.random.default_rng(a.seed))
    x = m.masses(y)/a.ell**2
    for u in a.energy_square:
        print("u", u, "active draws", np.count_nonzero(4*x[:, 0] < u), "of", len(x))
        for k, v in fixed(u, x).items():
            vals = v.sum(axis=1)
            print(f"  {k:>6}   {vals.mean():.7g}  SE {vals.std(ddof=1)/sqrt(len(vals)):.3g}")
    print("Monte Carlo errors. No observed events does not exclude a tail.")


if __name__ == "__main__":
    main()
