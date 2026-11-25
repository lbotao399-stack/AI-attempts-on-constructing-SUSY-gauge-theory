"""Exact Taylor-coefficient checks of the temporal SU(2) force identity."""

from fractions import Fraction
from math import comb


def haar_moment(degree):
    if degree % 2:
        return Fraction(0)
    half = degree // 2
    return Fraction(comb(2 * half, half), (half + 1) * 4**half)


def character(spin):
    previous = [0]
    current = [1]
    for _ in range(2 * spin):
        shifted = [0] + [2 * coefficient for coefficient in current]
        for degree, coefficient in enumerate(previous):
            shifted[degree] -= coefficient
        previous, current = current, shifted
    return current


def rotated_moment(degree, coefficients):
    return sum(coefficient * haar_moment(degree + power)
               for power, coefficient in enumerate(coefficients))


def verify():
    for spin in range(3):
        coefficients = character(spin)
        for degree in range(64):
            moment = rotated_moment(degree, coefficients)
            quadratic = Fraction(0)
            if degree >= 2:
                quadratic = degree * (degree - 1) * (
                    rotated_moment(degree - 2, coefficients) - moment
                )
            assert quadratic - 3 * degree * moment == -4 * spin * (spin + 1) * moment
    print("192 Haar-character Taylor coefficients verified exactly.")


if __name__ == "__main__":
    verify()
