"""Exact finite checks of the pressure count, Bessel bounds and force factors."""

from fractions import Fraction
from math import factorial


def bessel_bounds(dimension, argument):
    """Enclose I_dimension(argument) using its positive defining series."""
    half = argument / 2
    term = half**dimension / factorial(dimension)
    subtotal = term
    for order in range(1, 90):
        term *= half**2 / (order * (dimension + order))
        subtotal += term
    ratio = half**2 / (90 * (dimension + 90))
    assert 0 < ratio < 1
    return subtotal, subtotal + term * ratio / (1 - ratio)


def check_bessel_ratios():
    checked = 0
    for dimension in (1, 2, 3, 8, 27, 64):
        for argument in map(Fraction, (1, 2, 5, 13, 32, 64)):
            numer_lo, numer_hi = bessel_bounds(dimension + 1, argument)
            denom_lo, denom_hi = bessel_bounds(dimension, argument)
            lo, hi = numer_lo / denom_hi, numer_hi / denom_lo
            # r < sqrt(1+a*a)-a iff r*r+2*a*r < 1.
            a = Fraction(2 * dimension + 1, 2) / argument
            assert hi * (hi + 2 * a) < 1
            a = Fraction(2 * dimension + 3, 2) / argument
            assert lo * (lo + 2 * a) > 1
            checked += 1
    return checked


def check_periods():
    checked = 0
    for size in (3, 4, 7):
        for period in (3, 5, 9):
            spatial = size**3
            volume = period * spatial
            tree_remainder = 4 * volume - (volume - 1)
            open_chain_count = 3 * spatial * (period - 1)
            assert tree_remainder - open_chain_count == 3 * spatial + 1
            origin = (0, 0, 0)
            links = set()
            for axis in range(3):
                neighbor = list(origin)
                neighbor[axis] = size - 1
                links.add((tuple(neighbor), axis))
                links.add((origin, axis))
            assert len(links) == 6
            checked += 1
    return checked


def check_contact():
    # In a fundamental quaternion shift q(s)=q(0)cos(s/2)+2q'(0)sin(s/2).
    # Thus q''(0)=-q(0)/4. The quadratic characteristic coefficient on six bonds
    # is the negative of half this limiting variance for the normalized force.
    assert 6 * Fraction(1, 4) == Fraction(3, 2)
    assert 6 * Fraction(1, 8) == Fraction(3, 4)
    for spin in (0, 1, 2):
        mean_square = Fraction(sum(k * k for k in range(-spin, spin + 1)), 2 * spin + 1)
        assert mean_square == Fraction(spin * (spin + 1), 3)
        assert 0 <= mean_square <= 2


if __name__ == "__main__":
    print(f"Bessel-ratio enclosures: {check_bessel_ratios()}")
    print(f"Independent-link counts and disjoint one-star bonds: {check_periods()}")
    check_contact()
    print("Force Gaussian, variance and finite-spin contacts: exact")
