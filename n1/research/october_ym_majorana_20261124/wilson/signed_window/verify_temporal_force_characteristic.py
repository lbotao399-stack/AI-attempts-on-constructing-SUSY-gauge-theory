"""Replay the temporal force characteristic coefficientwise over the rationals."""

from fractions import Fraction
from math import comb, factorial

from pathlib import Path
from runpy import run_path

haar_helpers = run_path(str(Path(__file__).with_name("verify_temporal_gauge_force_contact.py")))
character = haar_helpers["character"]


def quaternion_moment(real_power, first_imaginary_power):
    if real_power % 2 or first_imaginary_power % 2:
        return Fraction(0)
    real_half = real_power // 2
    imaginary_half = first_imaginary_power // 2
    return Fraction(
        factorial(real_power) * factorial(first_imaginary_power),
        4 ** (real_half + imaginary_half)
        * factorial(real_half)
        * factorial(imaginary_half)
        * factorial(real_half + imaginary_half + 1),
    )


def original_coefficient(spin, degree, parameter):
    total = Fraction(0)
    for imaginary_power in range(0, degree + 1, 2):
        phase = (-1) ** (imaginary_power // 2)
        for real_power, coefficient in enumerate(character(spin)):
            moment = quaternion_moment(degree - imaginary_power + real_power, imaginary_power)
            total += coefficient * phase * parameter**imaginary_power * comb(degree, imaginary_power) * moment
    return total / ((2 * spin + 1) * factorial(degree))


def transfer_coefficient(spin, degree, parameter):
    if degree < 2 * spin or degree % 2:
        return Fraction(0)
    bessel_index = (degree - 2 * spin) // 2
    scaled_character = sum(
        (1 + parameter) ** (spin + weight) * (1 - parameter) ** (spin - weight)
        for weight in range(-spin, spin + 1)
    ) / (2 * spin + 1)
    return (
        scaled_character
        * (1 - parameter**2) ** bessel_index
        / (2**degree * factorial(bessel_index) * factorial(2 * spin + 1 + bessel_index))
    )


def verify():
    count = 0
    for spin in range(3):
        for parameter in map(Fraction, (0, "1/7", "3/5", "7/8")):
            for degree in range(29):
                assert original_coefficient(spin, degree, parameter) == transfer_coefficient(spin, degree, parameter)
                count += 1
    print(f"{count} Haar/complex-rotation coefficients agreed exactly.")


if __name__ == "__main__":
    verify()
