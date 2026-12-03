"""Exact finite checks for the charge projection and the moving SU(2) test."""

from fractions import Fraction
from itertools import product


def equal_at_fifth_root(left, right):
    """Equality modulo 1 + t + t^2 + t^3 + t^4, for degree at most four."""
    return len({a - b for a, b in zip(left, right, strict=True)}) == 1


def center_orbits():
    # On a uniform Z/5 orbit j, take Dg(j) = g(j+1), b(j) = z^(q*j).
    # E denotes the orbit average. Compare 25 E(g*b) with 25 E((P*g)*b),
    # where P*g = (sum_k z^(q*k) D^k g)/5.
    projections = 0
    shifts = 0
    for gauge in product((-1, 0, 1), repeat=5):
        for q in range(1, 5):
            raw = [0] * 5
            projected = [0] * 5
            for j, weight in enumerate(gauge):
                raw[(q * j) % 5] += weight
            for k in range(5):
                shifted = [0] * 5
                for j in range(5):
                    power = (q * (j + k)) % 5
                    shifted[power] += gauge[(j + k) % 5]
                assert equal_at_fifth_root(shifted, raw)
                shifts += 1
                projected = [a + b for a, b in zip(projected, shifted, strict=True)]
            assert equal_at_fifth_root(projected, [5 * a for a in raw])
            if len(set(gauge)) == 1:
                assert equal_at_fifth_root(projected, [0] * 5)
            if gauge == (1, 0, 0, 0, 0):
                assert not equal_at_fifth_root(projected, [0] * 5)
            projections += 1
    return projections, shifts


def haar_cosine(k):
    # (2/pi) integral_0^pi cos(k*t) sin(t)^2 dt.
    if k == 0:
        return Fraction(1)
    if abs(k) == 2:
        return Fraction(-1, 2)
    return Fraction(0)


def haar_controls():
    nulls = 0
    for n in range(3, 101):
        assert haar_cosine(n) == 0
        assert (haar_cosine(0) + haar_cosine(2 * n)) / 2 == Fraction(1, 2)
        for k in range(n - 2):
            assert (haar_cosine(n - k) + haar_cosine(n + k)) / 2 == 0
            nulls += 1
    return nulls


if __name__ == "__main__":
    projections, shifts = center_orbits()
    print(f"Z5 charge projectors: {projections} cases, {shifts} orbit shifts")
    print(f"SU2 Haar: 98 mean/norm pairs, {haar_controls()} zero pairings")
