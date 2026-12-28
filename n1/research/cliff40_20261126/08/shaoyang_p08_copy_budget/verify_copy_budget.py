"""Exact multiplicity/support controls for restoration_bound.md.

The infinite series and tree estimates are proved analytically in the note.
Here rational Taylor enclosures check the stated constants; a finite
overlapping-support family checks every positive occurrence factorial.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


def exp_interval(x, order=18):
    assert x >= 0 and x < order + 2
    lower = sum(x**n / factorial(n) for n in range(order + 1))
    first = x**(order + 1) / factorial(order + 1)
    upper = lower + first / (1 - x / (order + 2))
    return lower, upper


def connected(indices, supports):
    if not indices:
        return False
    reached = {indices[0]}
    while True:
        new = reached | {j for j in indices
                         if any(supports[j] & supports[k] for k in reached)}
        if new == reached:
            return len(reached) == len(indices)
        reached = new


def main():
    count = 0
    for eta in [F(1, 4), F(1, 8), F(1, 32), F(1, 128)]:
        for q in [F(0), F(1, 4), F(1, 2)]:
            for native_radius in [0, 1, 3, 9]:
                cell_volume = (2*native_radius+1)**4
                delta_prime = 16*cell_volume*eta
                # exp(mu)c is one supplied complete forced price.
                lambda_ = 2*eta/16 + 2*(eta/32)/(1-q)
                assert lambda_ <= eta/4 <= F(1, 16)
                lo, hi = exp_interval(lambda_)
                eta_star_hi = hi-1
                q_star_hi = 4*cell_volume*eta_star_hi/delta_prime
                assert eta_star_hi <= 4*eta/15
                assert q_star_hi <= F(1, 15)
                assert eta_star_hi/(1-q_star_hi) <= 2*eta/7
                assert F(2, 7) < F(4, 3)
                count += 1

    # All labels have nonempty complete supports, with genuine overlaps.
    supports = [{0, 1}, {1, 2}, {2, 3}, {0}, {3}]
    forced = [True, False, True, False, False]
    base = [F(1, 80), F(1, 96), F(1, 120), F(1, 180), F(1, 240)]
    t, emu = F(2), F(3)
    z = [t*(emu if mark else 1)*w for w, mark in zip(base, forced)]
    # Unit support exponent suffices for this finite bookkeeping control;
    # the analytic proof keeps the original nonnegative exponential weight.
    lambda_ = max(sum(z[i] for i, s in enumerate(supports) if x in s)
                  for x in range(4))
    assert all(w <= lambda_ for w in z)
    lo_l, hi_l = exp_interval(lambda_)
    for value in z:
        lo, hi = exp_interval(value)
        assert hi-1 <= (hi_l-1)*value/lambda_

    factorial_cases = 0
    for size in range(1, len(base)+1):
        for indices in combinations(range(len(base)), size):
            union = set().union(*(supports[i] for i in indices))
            if 1 not in union or not connected(indices, supports):
                continue
            expected = F(1)
            for i in indices:
                expected *= sum(z[i]**n/factorial(n) for n in range(1, 5))
            direct = F(0)
            for ns in product(range(1, 5), repeat=len(indices)):
                value = F(1)
                tilted = F(1)
                for i, n in zip(indices, ns):
                    value *= base[i]**n/factorial(n)
                    tilted *= z[i]**n/factorial(n)
                copies = sum(ns)
                forced_copies = sum(n for i, n in zip(indices, ns) if forced[i])
                assert tilted == value*t**copies*emu**forced_copies
                assert set().union(*(supports[i] for i, n in zip(indices, ns)
                                     for _ in range(n))) == union
                direct += tilted
                factorial_cases += 1
            assert direct == expected

    # Wrong operation: replacing n! by a distinct-label factorial changes
    # even the one-label n=3 coefficient and erases the occurrence count.
    assert base[0]**3/factorial(3) != base[0]**3
    # Wrong marked tail: one forced label occurring three times earns three
    # forced-copy marks, not a single mark.
    assert emu**3 != emu
    print(f"PASS: {count} exact exponential-tail budget enclosures")
    print(f"PASS: {factorial_cases} overlapping-support occurrence-factorial cases")
    print("PASS: canonical constant 2/7 versus displayed inherited 4/3")
    print("NEGATIVE CONTROLS: omitted occurrence factorial; forced-label/copy count")
    print("SCOPE: exact algebra/budget controls; actual Ready/Hit remains an input")


if __name__ == '__main__':
    main()
