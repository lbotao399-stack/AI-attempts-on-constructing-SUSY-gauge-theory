"""Finite undivided comparisons. Supply proven bounds, no sampling error model."""
from fractions import Fraction as Q


def propagated(caps, costs):
    """Sharp coordinate upper envelopes for (1) of paired-density.md."""
    v = list(map(Q, caps))
    b = list(map(Q, costs))
    if len(v) != 1+len(b) or min(v) < 0 or any(t < 1 for t in b):
        raise ValueError("need N+1 nonnegative caps and N costs >=1")
    for j in reversed(range(len(b))):
        v[j] = min(v[j], b[j]*(v[j+1]+Q(1, 2**(len(b)-j))))
    return tuple(v)


def scalar(caps, costs, sides, first=0):
    """Total bound with the smaller period's per-level site counts."""
    v = propagated(caps, costs)
    if (len(sides) != len(v) or not 0 <= first < len(v)
            or any(type(n) is not int or n < 1 for n in sides)):
        raise ValueError("bad side list or starting level")
    return sum(q*n**4 for q, n in zip(v[first:], sides[first:]))


def strict_floor(level, upper_ap, pair_floor, preparation,
                 movement, shell, filled):
    """Certify xi > level from the estimates in periodic-testing.md.

    level is a proposed nonnegative lower threshold. filled must bound
    the full AP 16-copy error with subtraction of the true xi. In particular
    a bound for the error with a chosen trial number does not suffice.
    All arguments must already enclose the indicated regulator limits.
    """
    x, b, s, p, m, h, f = map(Q, (level, upper_ap, pair_floor,
                                 preparation, movement, shell, filled))
    if min(x, s, p, m, h, f) < 0 or b <= 0:
        raise ValueError("nonnegative bounds and strictly positive AP upper")
    slack = s-p-m-h-b*x
    return slack > 0 and slack**16 > b**15*f
