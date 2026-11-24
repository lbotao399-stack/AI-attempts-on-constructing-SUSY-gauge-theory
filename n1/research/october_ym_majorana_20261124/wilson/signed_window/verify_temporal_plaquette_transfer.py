"""Exact electric center Fourier projections and Bessel bounds for slab multipliers."""

from fractions import Fraction
from itertools import product
from math import factorial

import sympy as sp


def bessel_bounds(order, argument, terms=18):
    total = sum(Fraction(argument**(2*k+order),
                         2**(2*k+order)*factorial(k)*factorial(k+order))
                for k in range(terms))
    first_omitted = Fraction(argument**(2*terms+order),
                             2**(2*terms+order)*factorial(terms)*factorial(terms+order))
    ratio = Fraction(argument**2, 4*(terms+1)*(terms+order+1))
    return total, total + first_omitted / (1-ratio)


def bessel_check():
    previous_low = None
    for dimension in range(1, 17):
        low1, high1 = bessel_bounds(dimension, 1)
        low2, high2 = bessel_bounds(dimension, 2)
        low, high = 2*low1/high2, 2*high1/low2
        if previous_low is not None:
            assert high < previous_low
        else:
            # e < 11/4 follows from its positive Taylor series, including its tail.
            e0 = sum(Fraction(1, factorial(a)) for a in range(7))
            assert e0 + Fraction(8, 7*factorial(7)) < Fraction(11, 4)
            assert (Fraction(11, 4) * high)**2 < 8
        previous_low = low


def center_sectors():
    bits = list(product((0, 1), repeat=3))
    unit = sp.eye(8)
    shift = {b: sp.Matrix(8, 8, lambda i, j: int(
        all((x ^ y) == z for x, y, z in zip(bits[i], bits[j], b)))) for b in bits}
    k = sp.Matrix(8, 8, lambda i, j: sp.prod(
        3 if x == y else 1 for x, y in zip(bits[i], bits[j])))
    times = 3
    z = sp.trace(k**times)
    total = sp.zeros(8)
    sectors = []
    for e in bits:
        signs = {b: (-1)**sum(i*j for i, j in zip(e, b)) for b in bits}
        projection = sum((signs[b] * shift[b] for b in bits), sp.zeros(8)) / 8
        assert projection**2 == projection and projection*k == k*projection
        assert projection.rank() == 1
        total += projection
        sector = sp.trace(projection*k**times)
        assert sector == sum(signs[b]*sp.trace(shift[b]*k**times) for b in bits) / 8
        assert sector == (4**(3 - sum(e))*2**sum(e))**times
        sectors.append(sector)
    assert total == unit and sum(sectors) == z
    for b in bits:
        ratio = sp.trace(shift[b] * k**times) / z
        assert abs(ratio) <= 1
    return z, sectors


if __name__ == "__main__":
    bessel_check()
    z, sectors = center_sectors()
    print(f"PASS: 16 rigorous SU(2) Bessel interval bounds, "
          f"eight center character/insertion projections, Z={z}, min sector={min(sectors)}.")
