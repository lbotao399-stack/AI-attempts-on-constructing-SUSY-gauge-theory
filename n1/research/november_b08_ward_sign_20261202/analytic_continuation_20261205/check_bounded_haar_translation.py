#!/usr/bin/env python3
"""Exact Neumann coefficients, constants, and complete clover variation.

The proof treats every representation.  No finite representation test is
used as a substitute for that theorem.  The lattice test retains all four
clover leaves on a full periodic five-to-the-four link array, with all four
spinor rows and all three adjoint-color source columns.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial
import json

import sympy as s


checks = Counter()


def verify(group, assertion):
    assert assertion, group
    checks[group] += 1


for order in range(1, 7):
    for degree in range(7):
        direct = sum(
            Fraction(1, 2 ** (2 * order + 2 * degree)
                     * factorial(k) * factorial(k + order)
                     * factorial(degree - k) * factorial(degree - k + order))
            for k in range(degree + 1)
        ) - sum(
            Fraction(1, 2 ** (2 * order + 2 * degree)
                     * factorial(k) * factorial(k + order - 1)
                     * factorial(degree - k) * factorial(degree - k + order + 1))
            for k in range(degree + 1)
        )
        integral = Fraction(
            factorial(2 * (degree + order)),
            4 ** (degree + order) * factorial(degree + order)
            * factorial(degree + order + 1) * factorial(degree)
            * factorial(degree + 2 * order),
        )
        verify("positive_Neumann_coefficients", direct == integral and direct > 0)

j, beta = s.symbols("j beta", positive=True)
verify("all_representation_scalar_algebra", s.factor(
    j * (2 * j + 1) / (beta + 2 * j) - 2 * j ** 2 / (3 * beta)
    - j * (4 * j * (beta - j) + 3 * beta) / (3 * beta * (beta + 2 * j))) == 0)
verify("all_representation_scalar_algebra", s.factor(
    j * (2 * j + 1) / (beta + 2 * j) - 2 * j / 3
    - j * (2 * (j - beta) + 3) / (3 * (beta + 2 * j))) == 0)
verify("rational_constant_budgets", Fraction(1, 2) - Fraction(1, 48) >= Fraction(1, 3))
verify("rational_constant_budgets", Fraction(3, 2) * Fraction(1, 3) == Fraction(1, 2))
verify("rational_constant_budgets", 3 <= 2 ** 2)
verify("rational_constant_budgets", Fraction(1, 2) - Fraction(1, 4) == Fraction(1, 4))
verify("rational_constant_budgets", 4 ** 2 * 2 ** 2 * 9 == 576)

pauli = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]),
         s.diag(1, -1)]
generators = [-s.I * matrix / 2 for matrix in pauli]
gamma = [
    s.Matrix([[0, 0, 0, -s.I], [0, 0, -s.I, 0],
              [0, s.I, 0, 0], [s.I, 0, 0, 0]]),
    s.Matrix([[0, 0, 0, -1], [0, 0, 1, 0],
              [0, 1, 0, 0], [-1, 0, 0, 0]]),
    s.Matrix([[0, 0, -s.I, 0], [0, 0, 0, s.I],
              [s.I, 0, 0, 0], [0, -s.I, 0, 0]]),
    s.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
              [1, 0, 0, 0], [0, 1, 0, 0]]),
]
spatial_planes = list(combinations(range(3), 2))
sites = list(product(range(5), repeat=4))
links = {}
for site in sites:
    for direction in range(4):
        choice = (sum((a + 1) * coordinate for a, coordinate in enumerate(site))
                  + 2 * direction) % 6
        cosine, sine = ((s.Rational(3, 5), s.Rational(4, 5)) if choice < 3
                        else (s.Rational(5, 13), s.Rational(12, 13)))
        links[site, direction] = cosine * s.eye(2) + s.I * sine * pauli[choice % 3]
verify("full_original_array", len(links) == 4 * 5 ** 4)


def move(site, direction, step):
    result = list(site)
    result[direction] = (result[direction] + step) % 5
    return tuple(result)


def loop(array, site, steps):
    value = s.eye(2)
    visited = []
    for direction, step in steps:
        if step == 1:
            visited.append((site, direction))
            value *= array[site, direction]
            site = move(site, direction, 1)
        else:
            site = move(site, direction, -1)
            visited.append((site, direction))
            value *= array[site, direction].H
    return value.applyfunc(s.expand), visited


def clover_leaves(array, site, i, k):
    paths = [
        [(i, 1), (k, 1), (i, -1), (k, -1)],
        [(k, 1), (i, -1), (k, -1), (i, 1)],
        [(i, -1), (k, -1), (i, 1), (k, 1)],
        [(k, -1), (i, 1), (k, 1), (i, -1)],
    ]
    return [loop(array, site, path) for path in paths]


def full_clover(array, site, i, k):
    leaves = clover_leaves(array, site, i, k)
    matrix = sum((value - value.H for value, _ in leaves), s.zeros(2)) / 8
    return matrix.applyfunc(s.expand)


def full_source_square(array, site):
    # Four spinor rows by all twelve spinor-color input positions.
    source = s.zeros(4, 12)
    curvature_square = 0
    for first, second in spatial_planes:
        curvature = full_clover(array, site, first, second)
        components = [s.expand(-2 * s.trace(generator * curvature))
                      for generator in generators]
        for color in range(3):
            curvature_square += components[color] ** 2
            for spin in range(4):
                source[:, 3 * spin + color] += (
                    gamma[first] * gamma[second])[:, spin] * components[color]
    verify("complete_magnetic_spin_color_square",
           s.expand(s.trace(source.H * source) - 4 * curvature_square) == 0)
    verify("complete_magnetic_spin_color_square", source.shape == (4, 12))


base = (2, 2, 2, 2)
cosine, sine = s.Rational(3, 5), s.Rational(4, 5)
full_source_square(links, base)
for first, second in spatial_planes:
    varied = (move(base, second, 1), first)
    original = clover_leaves(links, base, first, second)
    verify("complete_four_leaf_geometry",
           [varied in visited for _, visited in original] == [True, False, False, False])
    original_curvature = full_clover(links, base, first, second)
    transport = links[base, second]
    for color, generator in enumerate(generators):
        transported_generator = transport.H * generator * transport
        changed = dict(links)
        changed[varied] = ((cosine * s.eye(2) + 2 * sine * transported_generator)
                          * links[varied]).applyfunc(s.expand)
        verify("exact_unitary_transported_link",
               (changed[varied].H * changed[varied]).applyfunc(s.expand) == s.eye(2))
        new = clover_leaves(changed, base, first, second)
        expected_first = original[0][0] * (cosine * s.eye(2) - 2 * sine * generator)
        verify("complete_four_leaf_geometry",
               (new[0][0] - expected_first).applyfunc(s.expand) == s.zeros(2))
        for leaf in range(1, 4):
            verify("complete_four_leaf_geometry", new[leaf][0] == original[leaf][0])
        original_trace = s.trace(generator * original[0][0])
        q = s.trace(original[0][0]) / 2
        verify("exact_full_leaf_trace_variation", s.expand(
            s.trace(generator * new[0][0]) - cosine * original_trace - sine * q) == 0)
        changed_curvature = full_clover(changed, base, first, second)
        verify("exact_full_clover_variation", s.expand(
            -2 * s.trace(generator * (changed_curvature - original_curvature))
            + ((cosine - 1) * original_trace + sine * q) / 2) == 0)
        # The full two-by-two curvature is rebuilt, hence the untouched
        # colors as well as the chosen derivative color remain in the test.
        reconstructed = sum((-2 * s.trace(g * changed_curvature) * g
                             for g in generators), s.zeros(2))
        verify("all_three_curvature_colors",
               (reconstructed - changed_curvature).applyfunc(s.expand) == s.zeros(2))
        full_source_square(changed, base)

print(json.dumps({"status": "passed", "checks": dict(sorted(checks.items())),
                  "total": sum(checks.values()),
                  "scope": "exact full clovers and algebra; analytic proof keeps every representation"},
                 indent=2))
