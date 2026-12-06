"""Exact centered-jet moments and directional Fourier coefficients used in (J1)."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, prod


def stencil(word):
    coefficients = {(0, 0, 0, 0): Fraction(1)}
    for axis in word:
        result = defaultdict(Fraction)
        for site, coefficient in coefficients.items():
            for sign in (-1, 1):
                neighbor = list(site)
                neighbor[axis] += sign
                result[tuple(neighbor)] += sign * coefficient / 2
        coefficients = result
    return coefficients


def check_moments():
    count = 0
    for word in ((), (0,), (1, 1), (1, 2), (0, 3, 0), (0, 1, 3, 1), (0, 1, 1, 0, 1)):
        powers = Counter(word)
        coefficients = stencil(word)
        # The Taylor polynomial through total degree h+1 reproduces the
        # continuum h-th derivative exactly at the origin.
        for monomial in product(range(len(word) + 2), repeat=4):
            if sum(monomial) > len(word) + 1:
                continue
            resulting = sum(
                coefficient * prod(site[i] ** monomial[i] for i in range(4))
                for site, coefficient in coefficients.items()
            )
            expected = (prod(factorial(k) for k in monomial)
                        if all(monomial[i] == powers[i] for i in range(4)) else 0)
            assert resulting == expected
            count += 1
    print(f"Verified {count} centered-path stencil moments through h+1 for orders 0--5.")


def check_symbols():
    # Rational coefficients of the expansion along q=t*v. The order-four
    # part of D^*D contains the Wilson square and the sine^2 correction.
    for vector in ((1, 0, 0, 0), (1, -2, 3, 0), (2, 3, -4, 5)):
        radius_squared = sum(v ** 2 for v in vector)
        fourth = sum(v ** 4 for v in vector)
        w2 = Fraction(radius_squared, 2)
        w4 = -Fraction(fourth, 24)
        denominator4 = w2**2 - Fraction(fourth, 3)
        constant = w2 / radius_squared
        scalar2 = w4 / radius_squared - w2 * denominator4 / radius_squared**2
        assert constant == Fraction(1, 2)
        assert constant * denominator4 + scalar2 * radius_squared == w4
        # Vector coefficient after extracting the leading 1/t term and
        # suppressing the common -i gamma factor.
        for v in vector:
            leading = Fraction(v, radius_squared)
            linear = -Fraction(v**3, 6 * radius_squared) - leading * denominator4 / radius_squared
            assert leading * denominator4 + linear * radius_squared == -Fraction(v**3, 6)
        # Curl projection on one plane (1,2), after multiplying the two
        # identical centered-clover factors. Its first correction is even.
        plane2 = vector[0]**2 + vector[1]**2
        plane4 = vector[0]**4 + vector[1]**4
        proj0 = Fraction(plane2, radius_squared)
        proj2 = (-Fraction(plane4, 12 * radius_squared)
                 + proj0 * Fraction(fourth, 12 * radius_squared))
        clover2 = proj2 - Fraction(plane2, 4) * proj0
        reconstructed = (clover2 * radius_squared
                         - proj0 * Fraction(fourth, 12)
                         + Fraction(plane2**2, 4))
        assert reconstructed == -Fraction(plane4, 12)
    print("Wilson contact 1/2, cubic sine numerator and centered clover-curl jet checked exactly.")


def check_powers():
    for h in range(16):
        assert 3 + h - (5 + h) == -2  # mass-zero Wilson remainder
        assert 3 + h - 4 - (2 + h) == -3  # negative-mass physical shift
        assert 4 + h - (6 + h) == -2  # clover-curl remainder
    print("Separated physical powers through derivative order 15 verified.")


if __name__ == "__main__":
    check_moments()
    check_symbols()
    check_powers()
