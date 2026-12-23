"""Exact rational enclosures and tests for the saturated radial arc."""

from fractions import Fraction
from itertools import product
from math import factorial


def sinc_taylor(value, last_degree):
    return sum(
        (-1)**index * value ** (2 * index) / factorial(2 * index + 1)
        for index in range(last_degree + 1)
    )


def cosine_taylor(value, last_degree):
    return sum(
        (-1)**index * value ** (2 * index) / factorial(2 * index)
        for index in range(last_degree + 1)
    )


def exponential_bounds(value):
    degree = 16
    partial = sum(value**index / factorial(index) for index in range(degree + 1))
    tail = value ** (degree + 1) / factorial(degree + 1)
    return partial, partial + tail / (1 - value / (degree + 2))


def tilt(argument):
    return argument**2 / 2 - argument**3 / 3


def reference_enclosure():
    pi_lower, pi_upper = Fraction(333, 106), Fraction(355, 113)
    cells = 1024
    checks = 0
    arc_lower, outside_upper = Fraction(0), Fraction(0)
    rounding = 10**6
    for index in range(cells):
        left, right = Fraction(index, cells), Fraction(index + 1, cells)
        z_lower, z_upper = pi_lower * left / 2, pi_upper * right / 2
        y_upper = z_upper / 32
        sinc_lower = sinc_taylor(z_upper, 3)
        sinc_upper = sinc_taylor(z_lower, 4)
        exponent_lower = Fraction(35, 36) * pi_lower**2 * tilt(left)
        exponent_upper = pi_upper**2 * tilt(right)
        assert 0 < sinc_lower <= sinc_upper
        assert 0 <= exponent_lower <= exponent_upper < 2
        lower = sinc_lower**4 * (1 - y_upper**2 / 2)**4 * exponential_bounds(exponent_lower)[0]
        upper = sinc_upper**4 * (1 + Fraction(4, 9) * y_upper**2)**2 * exponential_bounds(exponent_upper)[1]
        assert lower >= Fraction(4, 5)
        assert upper <= Fraction(8, 5)
        cosine_lower = max(0, cosine_taylor(z_upper, 3))
        cosine_upper = cosine_taylor(z_lower, 4)
        overlap = max(0, min(right, Fraction(2, 3)) - max(left, Fraction(1, 3)))
        density_lower = rounding * lower * cosine_lower**2
        density_upper = rounding * upper * cosine_upper**2
        arc_lower += overlap * Fraction(density_lower.numerator // density_lower.denominator, rounding)
        outside_upper += (right - left - overlap) * Fraction(-(-density_upper.numerator // density_upper.denominator), rounding)
        checks += 4
    assert 5 * arc_lower >= 3 * outside_upper
    return checks + 1


def signed_arc_identity():
    """Use a piecewise uniform reference and continuous piecewise linear densities."""
    checks = 0
    arc = (0, 1, 0)
    for reference, corners in product(product(range(1, 4), repeat=3), product(range(4), repeat=4)):
        reference_mass = sum(reference)
        arc_mass = Fraction(reference[1], reference_mass)
        primitive = Fraction(0)
        normalization = Fraction(0)
        measured_arc = Fraction(0)
        signed_derivative = Fraction(0)
        for index, weight in enumerate(reference):
            height = Fraction(weight, reference_mass)
            left, right = corners[index:index + 2]
            new_primitive = primitive + height * (arc[index] - arc_mass)
            actual_cell = height * Fraction(left + right, 2)
            normalization += actual_cell
            measured_arc += arc[index] * actual_cell
            signed_derivative += (right - left) * (primitive + new_primitive) / 2
            primitive = new_primitive
        assert primitive == 0
        assert measured_arc == arc_mass * normalization - signed_derivative
        checks += 2
    return checks


def raw_vacuum_bound():
    checks = 0
    for count, normalization, successes, arc_loss in product(range(1, 7), range(1, 25), range(8), range(8)):
        gap = Fraction(1, 4)
        successful_mass = Fraction(successes, 8) * normalization
        displacement_cost = Fraction(arc_loss, 8) * normalization
        radial_cost = Fraction(3, 8) * normalization - successful_mass - displacement_cost
        allowance = gap**(-count)
        if successful_mass <= allowance:
            assert normalization <= Fraction(8, 3) * (allowance + radial_cost + displacement_cost)
            checks += 1
    return checks


if __name__ == "__main__":
    print(f"PASS {reference_enclosure() + signed_arc_identity() + raw_vacuum_bound()} exact checks")
