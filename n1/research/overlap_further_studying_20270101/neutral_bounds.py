"""Bounds for xi from *physical* enclosures, with exact rational arithmetic.

Each interval must include both regulator-limit errors. For the current option,
supply an upper bound on C_A J(r), and a lower bound on the minimum support
distance T at the larger radius. No inference of intervals from samples.
"""
from argparse import ArgumentParser
from fractions import Fraction as F


def bounds(scale, first, second, current=None):
    b = F(scale)
    lo0, hi0 = map(F, first)
    lo1, hi1 = map(F, second)
    if not (b > 1 and 0 <= lo0 <= hi0 and 0 <= lo1 <= hi1):
        raise ValueError("require b>1 and ordered nonnegative intervals")
    lo = max(F(0), (b*b*lo1-hi0)/(b*b-1))
    hi = min(hi0, hi1)
    if current is not None:
        r, distance, upper = map(F, current)
        if r <= 0 or distance < 4*r or upper < 0:
            raise ValueError("require r>0, T>=4r and C_A J(r)>=0")
        lo = max(lo, lo1-upper*r**5/(36*distance**4))
    if lo > hi:
        raise ValueError("inconsistent physical enclosures")
    return lo, hi


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("b", type=F)
    p.add_argument("--first", type=F, nargs=2, required=True, metavar=("LOW", "HIGH"))
    p.add_argument("--second", type=F, nargs=2, required=True, metavar=("LOW", "HIGH"))
    p.add_argument("--current", type=F, nargs=3, metavar=("r", "T", "UPPER"))
    a = p.parse_args()
    try:
        lo, hi = bounds(a.b, a.first, a.second, a.current)
    except ValueError as exc:
        p.error(str(exc))
    print(f"Conditional on supplied physical enclosures, {lo} <= xi <= {hi}")
