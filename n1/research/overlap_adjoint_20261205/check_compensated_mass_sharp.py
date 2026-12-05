#!/usr/bin/env python3
"""Exact controls for compensated mass constants and full terminal words.

The fixtures test finite algebra, not the original gauge expectation in
compensated_mass_sharp_constants.md, equation (12).
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import runpy

import sympy as sp


def scalar_checks():
    v = sp.Symbol("v", nonnegative=True)
    total = 0
    constants = []
    for k in range(1, 10):
        weights = [(-1) ** (j + 1) * comb(k, j) for j in range(1, k + 1)]
        constant = sp.prod(sp.Integer(j) ** weights[j - 1] for j in range(1, k + 1))
        constants.append(constant)
        assert sum(weights) == 1
        log_derivative = sum(weights[j - 1] * j / (1 + j * v) for j in range(1, k + 1))
        denominator = sp.prod(1 + j * v for j in range(1, k + 1))
        assert sp.cancel(log_derivative - sp.factorial(k) * v ** (k - 1) / denominator) == 0
        convexity_polynomial = sp.Poly(
            (k - 1) * denominator - v * sp.diff(denominator, v) + sp.factorial(k) * v**k,
            v,
        )
        assert convexity_polynomial.nth(k) == 0
        assert convexity_polynomial.nth(k - 1) == 0
        assert all(coefficient >= 0 for coefficient in convexity_polynomial.all_coeffs())
        denominator_polynomial = sp.Poly(denominator, v)
        for degree in range(max(0, k - 1)):
            assert convexity_polynomial.nth(degree) == (k - 1 - degree) * denominator_polynomial.nth(degree)
        for u, x in product(
            [sp.Integer(0), sp.Rational(1, 19), sp.Rational(2, 5), sp.Integer(1)],
            [sp.Rational(1, 16 * k), sp.Rational(1, 4 * k), sp.Rational(1, k)],
        ):
            value = sp.prod((u + j * x * (1 - u)) ** weights[j - 1] for j in range(1, k + 1))
            assert value >= u
            assert value >= constant * (u + x * (1 - u))
            assert value <= u + constant * x * (1 - u)
            if u == 0:
                assert value == constant * x
            total += 1
    assert constants[:4] == [1, sp.Rational(1, 2), sp.Rational(3, 8), sp.Rational(81, 256)]
    u, x = sp.symbols("u x")
    mass_term = x * (1 - u)
    third = (u + mass_term) ** 3 * (u + 3 * mass_term) / (u + 2 * mass_term) ** 3
    difference = mass_term**3 * (2 * u + 3 * mass_term) / (u + 2 * mass_term) ** 3
    assert sp.cancel(third - u - difference) == 0
    return total


def cached_pfaffian(matrix):
    @lru_cache(maxsize=None)
    def pf(indices):
        if not indices:
            return sp.Integer(1)
        result = sp.Integer(0)
        for position in range(1, len(indices)):
            if matrix[indices[0], indices[position]] == 0:
                continue
            rest = indices[1:position] + indices[position + 1 :]
            result += (-1) ** (position + 1) * matrix[indices[0], indices[position]] * pf(rest)
        return sp.cancel(result)

    return pf


def complete_majorana_checks():
    packet = Path(__file__).resolve().parent
    gamma, chir, spin_j = runpy.run_path(str(packet / "verify_overlap.py"))["spin_matrices"]()
    charge = sp.kronecker_product(spin_j.inv() * chir, sp.eye(3))
    chirality = sp.kronecker_product(chir, sp.eye(3))
    color_rotation = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
    rotation = sp.kronecker_product(gamma[3], color_rotation)
    identity = sp.eye(12)
    assert charge.T == -charge and charge.H * charge == identity
    orientation = cached_pfaffian(charge)(tuple(range(12)))
    assert orientation**2 == 1
    assert rotation.H == -rotation
    assert rotation * chirality + chirality * rotation == sp.zeros(12)
    fixtures = [identity, sp.zeros(12)]
    fixtures.extend((identity + amplitude * rotation).inv() for amplitude in [sp.Rational(3, 4), sp.Rational(4, 3)])
    total = 0
    for block, fine in product([3, 9, 27], fixtures):
        block = sp.Integer(block)
        contact = (1 - 1 / block) / 2
        assert fine + fine.H == 2 * fine.H * fine
        assert (charge * fine).T == -charge * fine
        shifted = fine + identity / (block * contact)
        terminal = (identity - shifted.inv() / (block * contact)) / contact
        top = contact**6 * cached_pfaffian(charge * shifted)(tuple(range(12))) / orientation
        assert top > 0
        assert (charge * terminal).T == -charge * terminal
        assert ((2 / (1 + 1 / block)) ** 2 * identity - terminal.H * terminal).is_positive_semidefinite
        terminal_pf = cached_pfaffian(charge * terminal)
        assert top * terminal_pf(tuple(range(12))) == cached_pfaffian(charge * fine)(tuple(range(12)))
        for degree in range(0, 13, 2):
            bound = (2 / (1 + 1 / block)) ** ((12 - degree) // 2)
            for indices in combinations(range(12), degree):
                complement = tuple(i for i in range(12) if i not in indices)
                coefficient = terminal_pf(complement)
                assert sp.simplify(coefficient * sp.conjugate(coefficient)) <= bound**2
                total += 1
        # Actual three-mass factor count is twelve singular coordinates,
        # hence three quartet factors and a Pfaffian degree of six in mass.
        mass = sp.Rational(1, 32 * int(block))
        p1 = cached_pfaffian(charge * (mass * identity + (1 - mass) * fine))(tuple(range(12))) / orientation
        p2 = cached_pfaffian(charge * (sp.sqrt(2) * mass * identity + (1 - sp.sqrt(2) * mass) * fine))(tuple(range(12))) / orientation
        p3 = cached_pfaffian(charge * (sp.sqrt(3) * mass * identity + (1 - sp.sqrt(3) * mass) * fine))(tuple(range(12))) / orientation
        compensated = sp.simplify(p1**3 * p3 / p2**3)
        assert compensated > 0
        assert top <= (contact + 32 * sp.sqrt(sp.Rational(8, 3))) ** 6 * compensated
    return total


def integration_order_checks():
    total = 0
    for volume, x in product(range(1, 13), [sp.Rational(1, 16), sp.Rational(1, 3)]):
        weight = x ** (3 * volume) / (1 + x ** (3 * volume))
        masses = [weight + (1 - weight) * (j * x) ** (3 * volume) for j in [1, 2, 3]]
        true_ratio = (weight + (1 - weight) * (sp.Rational(3, 8) * x) ** (3 * volume)) / weight
        after_ratio = masses[0] ** 3 * masses[2] / (masses[1] ** 3 * weight)
        assert sp.factor(true_ratio) == 1 + sp.Rational(3, 8) ** (3 * volume)
        assert sp.factor(after_ratio) == sp.Rational(8 * (1 + 3 ** (3 * volume)), (1 + 2 ** (3 * volume)) ** 3)
        assert true_ratio > 1 and after_ratio < 1
        assert after_ratio <= 16 * sp.Rational(3, 8) ** (3 * volume)
        if volume == 1:
            assert true_ratio == sp.Rational(539, 512)
            assert after_ratio == sp.Rational(224, 729)
        if volume == 2:
            assert true_ratio == sp.Rational(262873, 262144)
            assert after_ratio == sp.Rational(1168, 54925)
        total += 1
    return total


def free_symbol_checks():
    # The identities check the exact four-direction Wilson symbol and the
    # leading scalar coefficients. The lattice-sum estimates are analytic.
    entries = sp.symbols("a0:4")
    wilson = (sum(entries) - 1) ** 2 + sum(2 * a - a**2 for a in entries)
    assert sp.expand(wilson - 1 - 2 * sum(a * b for a, b in combinations(entries, 2))) == 0
    scaling = sp.Symbol("h")
    momenta = sp.symbols("p0:4", real=True)
    summed = sum(1 - sp.cos(scaling * p) for p in momenta)
    norm_squared = (summed - 1) ** 2 + sum(sp.sin(scaling * p) ** 2 for p in momenta)
    squared_overlap = (1 + (summed - 1) / sp.sqrt(norm_squared)) / 2
    expansion = sp.series(squared_overlap, scaling, 0, 4).removeO().expand()
    assert sp.simplify(expansion.coeff(scaling, 2) - sum(p**2 for p in momenta) / 4) == 0
    v = sp.Symbol("v")
    second = sp.log((1 + v) ** 2 / (1 + 2 * v))
    third = sp.log((1 + v) ** 3 * (1 + 3 * v) / (1 + 2 * v) ** 3)
    assert sp.diff(second, v, 2).subs(v, 0) / 2 == 1
    assert sp.diff(third, v, 2).subs(v, 0) == 0
    assert sp.diff(third, v, 3).subs(v, 0) / 6 == 2
    assert sp.simplify(3 * 16 * (2 * sp.pi**2) / (2 * sp.pi) ** 4) == 6 / sp.pi**2
    return 6


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(f"{scalar_checks()} exact scalar-grid checks; nine rational derivative/convexity identities passed.")
    print(f"{complete_majorana_checks()} full twelve-coordinate terminal-word checks passed.")
    print(f"{integration_order_checks()} exact same-field versus post-integration comparisons passed.")
    print(f"{free_symbol_checks()} exact free-symbol and logarithmic-coefficient checks passed.")
