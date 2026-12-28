"""Rational enclosures for the Fourier multipliers of one Wilson block step.

See simple_positive.md, sections 7 and 8. The stiffness argument is the
product kappa*beta and must be a nonnegative rational. This computes a
finite-resolution measurement response, not a Yang-Mills coupling.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

_jet = run_path(str(Path(__file__).with_name("jets.py")))
Simple, Characters = _jet["Simple"], _jet["Characters"]


class Enclosure(NamedTuple):
    low: F
    high: F
    first_power: int | None
    multiplicities: tuple[int, ...]


def enclosure(algebra, links, target, stiffness, degree):
    """Return bounds on E[chi_target]/dim(target) under the centered noise.

    links is a list of Dynkin rows, one per irreducible summand. If L is
    not faithful the measure on the simply connected group is constant
    along the kernel. Such cases are also supported for comparison.
    """
    lam = F(stiffness)
    if lam < 0 or type(degree) is not int or degree < 0:
        raise ValueError("nonnegative stiffness and integral degree required")
    if degree+2 <= lam:
        raise ValueError("increase the Taylor degree so degree+2 exceeds stiffness")
    g = Simple(algebra) if isinstance(algebra, str) else algebra
    c = Characters(g)
    rep = g.irrep(target)
    t = rep.highest_weight
    parts = Counter()
    dim = 0
    for labels in links:
        item = g.irrep(labels)
        parts[item.highest_weight] += 1
        parts[item.dual] += 1
        dim += 2*item.dimension
    if not dim:
        raise ValueError("nonempty link representation required")
    v = Counter({c.zero: 1})
    denom = num = F(0)
    wt = F(1)
    first = None
    multiplicities = []
    for j in range(degree+1):
        multiplicities.append(v[t])
        if first is None and v[t]:
            first = j
        denom += wt*v[c.zero]
        num += wt*v[t]/rep.dimension
        wt *= lam/((j+1)*dim)
        if j == degree:
            break
        new = Counter()
        for a, k in v.items():
            for b, n in parts.items():
                for w, mult in c.multiply_adams(a, b, 1):
                    if mult <= 0:
                        raise ArithmeticError("negative tensor product multiplicity")
                    new[w] += k*n*mult
        v = new
    # The dimension of the j-fold tensor gives a simple ratio tail.
    remainder = wt*dim**(degree+1)/(1-lam/(degree+2))
    if t == c.zero:
        lo = hi = F(1)
    else:
        # m*d <= dim^j, and the numerator divides m by d again.
        lo = num/(denom+remainder)
        hi = min(F(1), (num+remainder/rep.dimension**2)/denom)
        central = [g.irrep(w).center for w in parts]
        if any(phase and all(row[j] == 0 for row in central)
               for j, phase in enumerate(rep.center)):
            if num:
                raise ArithmeticError("center character and tensor powers disagree")
            lo = hi = F(0)
    return Enclosure(lo, hi, first, tuple(multiplicities))


def decimal_interval(lo, hi, places=12):
    if type(places) is not int or places < 1:
        raise ValueError("positive number of places required")
    scale = 10**places

    def decimal(n):
        a, b = divmod(n, scale)
        return f"{a}.{b:0{places}d}"

    return decimal(lo*scale//1), decimal(-(-hi*scale//1))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("algebra")
    cli.add_argument("--link", type=int, nargs="+", action="append", required=True)
    cli.add_argument("--target", type=int, nargs="+", required=True)
    cli.add_argument("--stiffness", type=F, default=F(1))
    cli.add_argument("--degree", type=int, default=12)
    cli.add_argument("--places", type=int, default=12)
    args = cli.parse_args()
    try:
        response = enclosure(args.algebra, args.link, args.target, args.stiffness, args.degree)
        low, high = decimal_interval(response.low, response.high, args.places)
    except ValueError as exc:
        cli.error(str(exc))
    print("First occurrence through the given degree:", response.first_power)
    print(f"Fourier multiplier in [{low}, {high}]")
