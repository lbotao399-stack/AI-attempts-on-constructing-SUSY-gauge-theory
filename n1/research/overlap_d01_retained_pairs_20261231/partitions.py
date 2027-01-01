"""Exact finite helicity and partition checks. These spectra are test data, not gauge histories."""
from fractions import Fraction as Q
from itertools import product


def check(h):
    if not h:
        raise ArithmeticError("failed finite identity")


def law(block, m):
    # An unmatched line has weight m. Each regular quaternion block contributes h_m.
    zeros, levels = block
    p = m**zeros
    for slope in levels:
        p *= (1 + slope**2*m**2) / (1 + slope**2)
    return p


def atom(block, slope, r, s, m):
    # r and s test the scalar and skew directions. Remove one occurrence only.
    zeros, levels = block
    if slope is None:
        return r * law((zeros - 1, levels), m)
    keep = list(levels)
    keep.remove(slope)
    return law((zeros, keep), m) * (r*m*slope**2 + s*slope) / (1 + slope**2)


def intensity(slope, t):
    return 1 / t**2 if slope is None else slope**2 / (1 + slope**2*t**2)


def variation(values):
    return sum(abs(x-y) for x, y in zip(values, values[1:]))


def run():
    # Include an endpoint at 1, a repeated height, an unmatched line and two kernel sizes.
    data = [(0, (Q(0),)), (0, (Q(1, 25),)), (0, (Q(2), Q(2))),
            (0, (Q(1), Q(8))), (1, (Q(4),)), (2, (Q(1),)), (4, (Q(2), Q(2)))]
    rows = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)),
            (Q(-12, 13), Q(5, 13)), (Q(7, 25), Q(-24, 25))]
    paths = falls = missing_tax = missing_motion = 0
    for t, nodes in product([Q(1, 128), Q(1, 7), Q(2, 3), Q(1)], [1, 2, 9, 23]):
        grid = [t*Q(i, nodes)**2 for i in range(nodes+1)]
        grid.insert(1, grid[0])
        Z = [sum(law(b, m) for b in data) for m in grid]
        check(0 < Z[0] <= Z[-1])
        price = 1 - Z[0]/Z[-1]
        for b in data:
            q, p = law(b, grid[0]), law(b, t)
            for slope in set(b[1]) | ({None} if b[0] else set()):
                w2 = intensity(slope, t)
                check(t*t*p*w2 <= p-q)
                for r, s in rows:
                    check(r*r+s*s == 1)
                    raw = [atom(b, slope, r, s, m) for m in grid]
                    tuned = [x*Z[0]/z for x, z in zip(raw, Z)]
                    size = max(map(abs, raw))
                    v, u = variation(raw), variation(tuned)
                    check(size*size <= p*p*w2)
                    check(v*v <= 4*(p-q)*p*w2)
                    check(u <= v + price*size)
                    check(u*u <= 9*p*p*w2)
                    paths += 1
                    falls += v > abs(raw[-1]-raw[0])
                    missing_tax += u > v
                    missing_motion += v*v > (p-q)**2*w2
    check(min(falls, missing_tax, missing_motion) > 0)
    print(f"PASS {paths} paths. Variation strictly exceeds the chord on {falls}.")
    print(f"Omitting the divisor term fails on {missing_tax}.")
    print(f"Omitting motion of the matrix numerator fails on {missing_motion}.")


if __name__ == "__main__":
    run()
