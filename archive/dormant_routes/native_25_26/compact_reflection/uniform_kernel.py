"""Rational outward enclosures for the two lattice reflection integrals."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

SCALE = 10**10
PI_LOWER = Q(333, 106)
PI_UPPER = Q(355, 113)
ALIAS_UPPER = 20 * (4 / PI_LOWER**2) ** 10


def lower(value):
    return Q((value.numerator * SCALE) // value.denominator, SCALE)


def upper(value):
    return -lower(-value)


def cos_partial(y, terms):
    return sum((-1) ** j * y ** (2 * j) / factorial(2 * j) for j in range(terms + 1))


@lru_cache(None)
def cos_bounds(u):
    """Enclose cos(pi u) by reflection and alternating series."""
    u %= 2
    if u > 1:
        return cos_bounds(2 - u)
    if u > Q(1, 2):
        lo, hi = cos_bounds(1 - u)
        return -hi, -lo
    if u == 0:
        return Q(1), Q(1)
    if u == Q(1, 2):
        return Q(0), Q(0)
    lo = lower(cos_partial(PI_UPPER * u, 7))
    hi = upper(cos_partial(PI_LOWER * u, 6))
    return max(Q(0), lo), min(Q(1), hi)


@lru_cache(None)
def at_vertex(u):
    cos_lo, cos_hi = cos_bounds(u)
    x_lo, x_hi = 2 - 2 * cos_hi, 2 - 2 * cos_lo
    if u:
        sin_lo, sin_hi = cos_bounds((1 - u) / 2)
        r_lo = lower((2 * sin_lo / (PI_UPPER * u)) ** 2)
        r_hi = min(Q(1), upper((2 * sin_hi / (PI_LOWER * u)) ** 2))
    else:
        r_lo = r_hi = Q(1)
    return x_lo, x_hi, r_lo, r_hi


def f(r):
    return r**10 * (3 - 2 * r**2) ** 2


def bins(count):
    ret = {}
    for freq in (3, 4):
        limits = []
        assert count % freq == 0
        for j in range(count):
            a, b = Q(j, count), Q(j + 1, count)
            x_lo, _, _, r_hi = at_vertex(a)
            _, x_hi, r_lo, _ = at_vertex(b)
            beta_lower = cos_bounds(b / 8)[0]
            H_lower = x_lo**2 + f(r_lo) * beta_lower**2
            H_upper = x_hi**2 + f(r_hi) + ALIAS_UPPER
            G_lower = x_lo / H_upper
            G_upper = x_hi / H_lower
            c_lower = min(cos_bounds(freq * a)[0], cos_bounds(freq * b)[0])
            c_upper = max(cos_bounds(freq * a)[1], cos_bounds(freq * b)[1])
            limits.append(
                (
                    lower(c_lower * (G_lower if c_lower >= 0 else G_upper)),
                    upper(c_upper * (G_upper if c_upper >= 0 else G_lower)),
                )
            )
        ret[freq] = limits
    return ret


def check():
    def atan_sum(q, m):
        return sum((-1) ** j * q ** (2 * j + 1) / (2 * j + 1) for j in range(m + 1))

    # Multiply the alternating arctangent enclosures in Machin's identity.
    assert PI_LOWER < 16 * atan_sum(Q(1, 5), 5) - 4 * atan_sum(Q(1, 239), 2)
    assert 16 * atan_sum(Q(1, 5), 4) - 4 * atan_sum(Q(1, 239), 1) < PI_UPPER
    M = 384
    for freq, intervals in bins(M).items():
        hi = [int(bound * SCALE) for _, bound in intervals]
        lo = [int(bound * SCALE) for bound, _ in intervals]
        print(freq, Q(sum(lo), M * SCALE), Q(sum(hi), M * SCALE))
        target = {3: -Q(1, 20), 4: -Q(1, 100)}[freq]
        margin = M * SCALE * target - sum(hi)
        assert margin > 0
        # Each folded sub-arc has discrepancy at most 2/N.
        threshold = 1 + (2 * M * sum(abs(k) for k in hi)) // margin
        worst = (-10, None)
        for N in range(9, threshold, 3):
            starts = [(j * N + 2 * M - 1) // (2 * M) for j in range(M)]
            starts.append(N // 2 + 1)
            counts = [2 * (b - a) for a, b in zip(starts, starts[1:])]
            counts[0] -= 1
            counts[-1] -= N % 2 == 0
            assert min(counts) >= 0 and sum(counts) == N
            bound = Q(sum(n * y for n, y in zip(counts, hi)), N * SCALE)
            if bound > worst[0]:
                worst = (bound, N)
            assert bound < target, (N, bound)
        expected = {
            3: (20545, -Q(417361423, 7500000000), 9),
            4: (20794, -Q(1992499559, 120000000000), 12),
        }
        assert (threshold, *worst) == expected[freq]
        print(
            "all N at least",
            threshold,
            "by discrepancy; smaller compatible worst upper bound",
            worst,
        )


if __name__ == "__main__":
    check()
