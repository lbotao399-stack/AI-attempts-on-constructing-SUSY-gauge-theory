#!/usr/bin/env python3
"""Exact original-clover and weighted-translation checks.

The analytic proof controls the entire SU(2) representation spectrum.
These finite checks retain all four clover leaves and all three colour
coefficients.  No field, source, or transfer-state deletion is performed.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json

import sympy as sy


checks = Counter()


def require(group, assertion):
    if not assertion:
        raise AssertionError(group)
    checks[group] += 1


def matrix_zero(matrix):
    return all(sy.expand(entry) == 0 for entry in matrix)


pauli = [sy.Matrix([[0, 1], [1, 0]]),
         sy.Matrix([[0, -sy.I], [sy.I, 0]]),
         sy.diag(1, -1)]
generators = [-sy.I * matrix / 2 for matrix in pauli]

# Symbolic identities, before using unit norm or any chosen gauge field.
q = sy.symbols("q0:4", real=True)
cosine, sine = sy.symbols("cosine sine", real=True)
leaf = q[0] * sy.eye(2) + sy.I * sum(
    (q[a + 1] * pauli[a] for a in range(3)), sy.zeros(2))
qnorm = sum(value ** 2 for value in q)
full_difference_square = 0
for color, generator in enumerate(generators):
    differences = []
    for orientation in (-1, 1):
        shifted = leaf * (cosine * sy.eye(2) - 2 * orientation * sine * generator)
        original_coefficients = [-sy.trace(g * leaf) / 2 for g in generators]
        new_coefficients = [-sy.trace(g * shifted) / 2 for g in generators]
        difference = [sy.expand(b - a) for a, b in zip(
            original_coefficients, new_coefficients)]
        differences.append(difference)
        square = sy.expand(sum(value ** 2 for value in difference))
        full_difference_square += square
        scalar_difference = sy.trace(shifted - leaf) / 2
        require("symbolic_full_chord", sy.expand(
            square + scalar_difference ** 2 / 4
            - ((1 - cosine) ** 2 + sine ** 2) * qnorm / 4) == 0)
    second_difference = [-differences[0][a] - differences[1][a]
                         for a in range(3)]
    require("symbolic_second_difference", all(sy.expand(
        second_difference[a] - (cosine - 1) * q[a + 1]) == 0
        for a in range(3)))
    require("symbolic_second_difference", sy.expand(
        sum(value ** 2 for value in second_difference)
        - (1 - cosine) ** 2 * sum(value ** 2 for value in q[1:])) == 0)

claimed_floor_identity = (
    sine ** 2 + sine ** 2 * q[0] ** 2 / 2
    + sy.Rational(3, 2) * (1 - cosine) ** 2 * (1 - q[0] ** 2))
require("symbolic_six_shift_identity", sy.expand(
    full_difference_square - claimed_floor_identity
    - (sine ** 2 + sy.Rational(3, 2) * (1 - cosine) ** 2)
    * (qnorm - 1)) == 0)

# All four leaves on one complete periodic five-to-the-four link array.
# The noncommuting link field and loop convention are the original ones
# used in the independent bounded-translation predecessor's checker.
sites = list(product(range(5), repeat=4))
links = {}
for site in sites:
    for direction in range(4):
        choice = (sum((a + 1) * coordinate for a, coordinate in enumerate(site))
                  + 2 * direction) % 6
        c, s = ((sy.Rational(3, 5), sy.Rational(4, 5)) if choice < 3
                else (sy.Rational(5, 13), sy.Rational(12, 13)))
        links[site, direction] = c * sy.eye(2) + sy.I * s * pauli[choice % 3]
require("complete_gauge_array", len(links) == 4 * 5 ** 4)


def move(site, direction, step):
    result = list(site)
    result[direction] = (result[direction] + step) % 5
    return tuple(result)


def loop(array, site, steps):
    result = sy.eye(2)
    visited = []
    for direction, step in steps:
        if step == 1:
            visited.append((site, direction))
            result *= array[site, direction]
            site = move(site, direction, 1)
        else:
            site = move(site, direction, -1)
            visited.append((site, direction))
            result *= array[site, direction].H
    return result.applyfunc(sy.expand), visited


def leaves(array, site, first, second):
    paths = [
        [(first, 1), (second, 1), (first, -1), (second, -1)],
        [(second, 1), (first, -1), (second, -1), (first, 1)],
        [(first, -1), (second, -1), (first, 1), (second, 1)],
        [(second, -1), (first, 1), (second, 1), (first, -1)],
    ]
    return [loop(array, site, path) for path in paths]


def clover(array, site, first, second):
    matrices = leaves(array, site, first, second)
    result = sum((value - value.H for value, _ in matrices), sy.zeros(2)) / 8
    return result.applyfunc(sy.expand)


base = (2, 2, 2, 2)
c, s = sy.Rational(3, 5), sy.Rational(4, 5)
for first, second in combinations(range(3), 2):
    varied = (move(base, second, 1), first)
    before = leaves(links, base, first, second)
    require("one_varied_original_leaf",
            [varied in visited for _, visited in before] == [True, False, False, False])
    old_clover = clover(links, base, first, second)
    old_coefficients = [-2 * sy.trace(g * old_clover) for g in generators]
    full_square = 0
    for color, generator in enumerate(generators):
        both_shifts = []
        transport = links[base, second]
        transported = transport.H * generator * transport
        for orientation in (-1, 1):
            shifted_links = dict(links)
            shifted_links[varied] = (
                (c * sy.eye(2) + 2 * orientation * s * transported)
                * links[varied]).applyfunc(sy.expand)
            after = leaves(shifted_links, base, first, second)
            require("full_leaf_transport", matrix_zero(
                after[0][0] - before[0][0]
                * (c * sy.eye(2) - 2 * orientation * s * generator)))
            require("untouched_spectator_leaves", all(
                after[a][0] == before[a][0] for a in (1, 2, 3)))
            new_clover = clover(shifted_links, base, first, second)
            new_coefficients = [-2 * sy.trace(g * new_clover) for g in generators]
            differences = [sy.expand(b - a) for a, b in zip(
                old_coefficients, new_coefficients)]
            both_shifts.append(differences)
            square = sy.expand(sum(value ** 2 for value in differences))
            full_square += square
            require("complete_chord_bound", square <= (1 - c) / 2)
        second_difference = [-both_shifts[0][a] - both_shifts[1][a]
                             for a in range(3)]
        require("complete_second_difference_bound", sy.expand(
            sum(value ** 2 for value in second_difference)) <= (1 - c) ** 2)
    traced_leaf = sy.trace(before[0][0]) / 2
    expected = (s ** 2 + s ** 2 * traced_leaf ** 2 / 2
                + sy.Rational(3, 2) * (1 - c) ** 2 * (1 - traced_leaf ** 2))
    require("actual_full_clover_six_shift_identity", sy.expand(full_square - expected) == 0)
    require("actual_full_clover_uniform_floor", full_square >= s ** 2)

# Exact weighted commutators on entire finite translation spaces.
# Nonconstant real multiplication and a complex column test adjoints.
for size in (3, 5, 7):
    translation = sy.zeros(size)
    for index in range(size):
        translation[index, (index + 1) % size] = 1
    multiplier = sy.diag(*[sy.Rational(index * index - 2, size + index + 1)
                           for index in range(size)])
    column = sy.Matrix([sy.Rational(index + 1, size) + sy.I * (index % 3 - 1)
                        for index in range(size)])
    for original_translation in (translation, translation.H):
        difference = original_translation * multiplier * original_translation.H - multiplier
        commutator = original_translation * multiplier - multiplier * original_translation
        require("weighted_commutator_matrix_identity", matrix_zero(
            difference * commutator - difference ** 2 * original_translation))
        lhs = (column.H * difference * commutator * column)[0]
        rhs = (((original_translation.H - sy.eye(size)) * difference * column).H
               * multiplier * column)[0] - (
                   (difference * multiplier * column).H
                   * (original_translation - sy.eye(size)) * column)[0]
        require("weighted_commutator_column_identity", sy.expand(lhs - rhs) == 0)
        require("inverse_translation_second_difference", matrix_zero(
            original_translation.H * difference * original_translation - difference
            - (2 * multiplier - original_translation.H * multiplier * original_translation
               - original_translation * multiplier * original_translation.H)))
        require("inverse_translation_error_split", matrix_zero(
            (original_translation.H - sy.eye(size)) * difference
            - (original_translation.H * difference * original_translation
               * (original_translation.H - sy.eye(size))
               + original_translation.H * difference * original_translation - difference)))

# Exact scalar budgets; endpoints include zero kinetic moment.
require("rational_constants", Fraction(31, 32) ** 2 >= Fraction(15, 16))
require("rational_constants", Fraction(5, 2) ** 2 >= 6)
require("rational_constants", Fraction(15, 4) - Fraction(5, 4) >= 2)
require("rational_constants", 32 * 25 == 800 and 32 * 9 == 288)
require("rational_constants", 800 * 18 == 14400)
require("rational_constants", 6 * 3 == 18 and Fraction(18, 72) == Fraction(1, 4))
for beta in (Fraction(1), Fraction(2), Fraction(7), Fraction(100)):
    for moment in (Fraction(0), Fraction(1, 100), Fraction(3, 7), Fraction(1000)):
        displacement = 1 / (beta + 72 * moment)
        require("all_period_translation_choice", 0 < displacement <= 1 / beta <= 1)
        require("all_period_translation_choice", 18 * displacement * moment <= Fraction(1, 4))
        require("final_bound_substitution", displacement / (14400 * moment + 288 * displacement)
                == 1 / (14400 * moment * (beta + 72 * moment) + 288))

print(json.dumps({
    "status": "passed",
    "total_exact_assertions": sum(checks.values()),
    "groups": dict(sorted(checks.items())),
    "scope": "complete clover trace identities, weighted translations, and constants; no interacting integral",
}, indent=2))
