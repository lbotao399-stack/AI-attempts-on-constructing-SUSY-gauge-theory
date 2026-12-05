#!/usr/bin/env python3
"""Exact finite controls for the fixed-floor compensation hierarchy.

The all-order centered-quantile proof and the limiting gauge inequality
are analytic. These checks do not evaluate the physical gauge integral.
The twelve-coordinate fixtures retain one full four-spin/three-color
Majorana space, not an entire physical N**4 lattice.
"""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import comb
from pathlib import Path
import json
import runpy

import sympy as sp


def constant(order):
    return sp.prod(
        sp.Integer(j) ** ((-1) ** (j + 1) * comb(order, j))
        for j in range(1, order + 1)
    )


def scalar(order, floor, squared_singular):
    coefficient = Fraction(constant(order))
    return reduce(
        lambda a, b: a * b,
        (
            (squared_singular + Fraction(j) * floor * (1 - squared_singular) / coefficient)
            ** ((-1) ** (j + 1) * comb(order, j))
            for j in range(1, order + 1)
        ),
        Fraction(1),
    )


def symbolic_checks():
    z = sp.Symbol('z', nonnegative=True)
    products = []
    harmonic_checks = 0
    for order in range(1, 9):
        weights = [(-1) ** (j + 1) * comb(order, j) for j in range(1, order + 1)]
        assert sum(weights) == 1
        assert sum(sp.Rational(weights[j - 1], j) for j in range(1, order + 1)) == sp.harmonic(order)
        harmonic_checks += 1
        if order <= 5:
            products.append(sp.prod((1 + j * z / constant(order)) ** weights[j - 1]
                                    for j in range(1, order + 1)))
    monotonicity_checks = 0
    for lower, upper in zip(products, products[1:]):
        numerator, denominator = sp.fraction(sp.cancel(lower - upper))
        numerator = sp.Poly(numerator, z)
        denominator = sp.Poly(denominator, z)
        assert all(c >= 0 for c in numerator.all_coeffs())
        assert any(c > 0 for c in numerator.all_coeffs())
        assert all(c > 0 for c in denominator.all_coeffs())
        assert numerator.eval(0) == 0
        monotonicity_checks += 1
    assert [constant(k) for k in range(1, 5)] == [1, sp.Rational(1, 2), sp.Rational(3, 8), sp.Rational(81, 256)]
    # The exact relation to the old physical three-mass product.
    u, mass_squared = sp.symbols('u mass_squared')
    floor = sp.Rational(3, 8) * mass_squared
    new = sp.prod((u + j * floor * (1 - u) / constant(3)) ** ((-1)**(j+1)*comb(3,j))
                  for j in range(1,4))
    old = (u + mass_squared*(1-u))**3 * (u + 3*mass_squared*(1-u)) / (u + 2*mass_squared*(1-u))**3
    assert sp.cancel(new-old) == 0
    return harmonic_checks, monotonicity_checks


def rational_grid_checks():
    count = 0
    for floor in (Fraction(1, 4), Fraction(3, 8*96**2), Fraction(3, 8*288**2)):
        for u in (Fraction(0), floor/2, floor, 2*floor, Fraction(1, 19), Fraction(2, 5), Fraction(1)):
            previous = None
            for order in range(1, 9):
                value = scalar(order, floor, u)
                assert max(u, floor) <= value <= u + floor * (1-u) <= 1
                if previous is not None:
                    assert value <= previous
                    if 0 < u < 1:
                        assert value < previous
                if u == 0:
                    assert value == floor
                if u == 1:
                    assert value == 1
                previous = value
                count += 1
    return count


def complete_source_checks():
    packet = Path(__file__).resolve().parent
    existing = runpy.run_path(str(packet / 'check_compensated_mass_sharp.py'))
    cached_pfaffian = existing['cached_pfaffian']
    gamma, chir, spin_j = runpy.run_path(str(packet / 'verify_overlap.py'))['spin_matrices']()
    charge = sp.kronecker_product(spin_j.inv() * chir, sp.eye(3))
    chirality = sp.kronecker_product(chir, sp.eye(3))
    identity = sp.eye(12)
    rotation = sp.kronecker_product(gamma[3], sp.Matrix([[0,1,0],[-1,0,0],[0,0,0]]))
    orientation = cached_pfaffian(charge)(tuple(range(12)))
    assert orientation**2 == 1
    fixtures = [identity, sp.zeros(12), (identity + sp.Rational(3,4)*rotation).inv()]
    word_checks = 0
    hierarchy_checks = 0
    for block in (3, 9):
        contact = (1-sp.Rational(1, block))/2
        floor = Fraction(3, 8*(32*block)**2)
        for fine in fixtures:
            assert fine + fine.H == 2*fine.H*fine
            assert (charge*fine).T == -charge*fine
            assert fine.H == chirality*fine*chirality
            shifted = fine + identity/(block*contact)
            terminal = (identity - shifted.inv()/(block*contact))/contact
            top = contact**6 * cached_pfaffian(charge*shifted)(tuple(range(12)))/orientation
            terminal_pfaffian = cached_pfaffian(charge*terminal)
            assert top > 0
            assert (charge*terminal).T == -charge*terminal
            maximal_coefficient_squared = sp.Integer(0)
            for degree in range(0,13,2):
                for indices in combinations(range(12),degree):
                    complement = tuple(i for i in range(12) if i not in indices)
                    coefficient = top*terminal_pfaffian(complement)
                    squared = sp.cancel(coefficient*sp.conjugate(coefficient))
                    assert squared.is_Rational and squared >= 0
                    maximal_coefficient_squared = max(maximal_coefficient_squared,squared)
                    word_checks += 1
            spectrum = (fine.H*fine).eigenvals()
            assert sum(spectrum.values()) == 12
            assert all(multiplicity % 4 == 0 for multiplicity in spectrum.values())
            previous = None
            vacuum = cached_pfaffian(charge*fine)(tuple(range(12)))/orientation
            for order in (1, 2, 3, 4, 5):
                density = Fraction(1)
                for u,multiplicity in spectrum.items():
                    density *= scalar(order,floor,Fraction(u)) ** (multiplicity//4)
                density = sp.Rational(density.numerator,density.denominator)
                assert vacuum <= density <= 1
                if previous is not None:
                    assert density <= previous
                # This rational constant is smaller than the stated one,
                # because 3/2 < sqrt(8/3). It is sufficient on these fixtures.
                assert sp.Rational(3,2)**2 < sp.Rational(8,3)
                assert maximal_coefficient_squared <= sp.Integer(97)**12*density**2
                previous = density
                hierarchy_checks += 1
    return word_checks,hierarchy_checks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    harmonic, symbolic = symbolic_checks()
    scalar_grid = rational_grid_checks()
    words, source_orders = complete_source_checks()
    print(json.dumps({
        'exact_harmonic_binomial_identities': harmonic,
        'exact_all_argument_adjacent_order_polynomial_checks': symbolic,
        'exact_fixed_floor_scalar_grid_checks': scalar_grid,
        'full_twelve_coordinate_even_source_word_checks': words,
        'full_twelve_coordinate_source_compensation_order_checks': source_orders,
        'scope': 'finite algebra only; unrestricted gauge normalization remains open'
    },indent=2))
