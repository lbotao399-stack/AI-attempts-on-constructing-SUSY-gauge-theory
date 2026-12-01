"""Rational enclosure for the rooted nearest-neighbor clover covariance."""
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_fine_clover_covariance import combine


def nearest_covariance(order):
    # Single-axis moments of 4 cos²(k/2), with up to two extra marked factors.
    plain, marked, twice = [
        [comb(2*(n+j), n+j) for n in range(order+2)] for j in range(3)
    ]
    other = combine(plain, plain)
    returns = combine(other, other)
    # 2 cos(k3) = 4 c3 - 2. The unmarked third axis includes all k4 moments.
    weighted = [a-2*b for a, b in zip(combine(marked, plain), other)]
    first = combine(combine(marked, marked), weighted)
    second = combine(combine(twice, marked), weighted)
    partial = sum(Fraction(4*first[n]-second[n],256*16**n) for n in range(order))
    end = Fraction(returns[order],16**order)
    step = end-Fraction(returns[order+1],16**(order+1))
    # 0 <= 1-c1*c2*cos(k3) <= (1-c1)+(1-c2)+2*(1-c3).
    upper = partial+end/2
    return upper-4*step, upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    lo, hi = nearest_covariance(512)
    scale = 10**10
    assert 165042649 < scale*lo <= scale*hi < 165043616
    assert 1815938 < scale*2*lo**2/3 <= scale*2*hi**2/3 < 1815960
    print("165042649 < 10^10 times the rooted nearest-neighbor covariance < 165043616")
    print("1815938 < 10^10 times the signed connected four-clover coefficient < 1815960")
