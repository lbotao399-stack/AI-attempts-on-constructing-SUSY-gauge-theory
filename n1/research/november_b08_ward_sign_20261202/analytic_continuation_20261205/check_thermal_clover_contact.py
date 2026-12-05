#!/usr/bin/env python3
"""Exact thermal polar placement, complete clover shifts, and constants.

The polar fixture has two gauge positions and all 64 Fock occupations.
It is an algebra fixture, not a two-point replacement of the physical
gauge measure.  The clover fixture retains the entire periodic 5^4 link
array, four clover leaves, four spinor rows and three adjoint colors.
The analytic theorem, not these finite fixtures, treats every physical
transfer eigenvalue and every Haar representation.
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


def clean(matrix):
    return matrix.applyfunc(s.cancel)


# Complete 2 x 64-dimensional algebra fixture.  Its matrices are
# simultaneously block diagonal only because this chosen density is
# diagonal in occupation number; every occupation is present in the sums.
gauge_swap = s.Matrix([[0, 1], [1, 0]])
kinetic_root = s.Matrix([[1, s.Rational(3, 5)], [s.Rational(3, 5), 1]])
verify("complete_gauge_commutation",
       gauge_swap * kinetic_root == kinetic_root * gauge_swap)
verify("complete_gauge_commutation", kinetic_root.det() > 0)

partition = s.S.Zero
polar_square_sum = s.S.Zero
potential_translation_sum = s.S.Zero
kinetic_translation_sum = s.S.Zero
commutator_square_sum = s.S.Zero
max_relative = s.S.Zero
max_relative_shifted = s.S.Zero
occupations = []

for occupation in range(64):
    occupations.append(occupation)
    parameter = 100 + occupation
    left = 3 * (parameter ** 2 - 1) + 10 * parameter
    right = 3 * (parameter ** 2 - 1) - 10 * parameter
    multiplication = s.diag(left, right)
    factor = kinetic_root * multiplication
    polar = s.Matrix([[parameter ** 2 - 1, -2 * parameter],
                      [2 * parameter, parameter ** 2 - 1]]) / (parameter ** 2 + 1)
    absolute = clean(polar.T * factor)
    shifted_factor = gauge_swap * factor * gauge_swap
    shifted_polar = gauge_swap * polar * gauge_swap
    shifted_absolute = gauge_swap * absolute * gauge_swap
    shifted_multiplication = gauge_swap * multiplication * gauge_swap
    relative = multiplication.inv() * (shifted_multiplication - multiplication)
    shifted_relative = (shifted_multiplication.inv()
                        * (shifted_multiplication - multiplication))

    verify("complete_polar_factorization", clean(polar.T * polar) == s.eye(2))
    verify("complete_polar_factorization", absolute == absolute.T)
    verify("complete_polar_factorization", absolute[0, 0] > 0 and absolute.det() > 0)
    verify("complete_polar_factorization", polar * absolute == factor)
    verify("complete_polar_factorization",
           shifted_polar * shifted_absolute == shifted_factor)
    verify("both_relative_increments", factor * relative == shifted_factor - factor)
    verify("both_relative_increments",
           shifted_factor * shifted_relative == shifted_factor - factor)

    difference = s.eye(2) - shifted_polar.T * polar
    verify("weighted_polar_Sylvester_identity", clean(
        shifted_absolute * difference + difference * absolute
        - shifted_absolute * shifted_relative + relative.T * absolute) == s.zeros(2))

    thermal_weight = absolute ** 6
    kinetic_weight = clean(polar * thermal_weight * polar.T)
    shifted_weight = gauge_swap * thermal_weight * gauge_swap
    verify("full_thermal_placement",
           thermal_weight == (factor.T * factor) ** 3)
    verify("full_thermal_placement",
           kinetic_weight == (factor * factor.T) ** 3)
    verify("full_thermal_placement",
           clean(thermal_weight * absolute - absolute * thermal_weight) == s.zeros(2))
    verify("full_thermal_placement", clean(
        shifted_weight * shifted_absolute - shifted_absolute * shifted_weight) == s.zeros(2))
    verify("noncommuting_placement_countercheck", clean(
        shifted_weight * absolute - absolute * shifted_weight) != s.zeros(2))
    verify("noncommuting_placement_countercheck", clean(
        absolute * shifted_absolute - shifted_absolute * absolute) != s.zeros(2))
    verify("full_thermal_placement", s.trace(thermal_weight) == s.trace(kinetic_weight))

    # The negative-shift commutator identity uses the original thermal
    # density.  This swap fixture has V^{-1}=V, without changing the identity.
    commutator = gauge_swap * polar - polar * gauge_swap
    verify("negative_shift_commutator", clean(
        commutator - gauge_swap * (polar - shifted_polar)) == s.zeros(2))
    polar_difference = shifted_polar - polar
    polar_square = s.trace(polar_difference.T * polar_difference * thermal_weight)
    relative_norm = max(abs(relative[0, 0]), abs(relative[1, 1]))
    shifted_relative_norm = max(abs(shifted_relative[0, 0]), abs(shifted_relative[1, 1]))
    verify("exact_weighted_polar_inequality", polar_square <= (
        relative_norm ** 2 + shifted_relative_norm ** 2) * s.trace(thermal_weight))

    partition += s.trace(thermal_weight)
    polar_square_sum += polar_square
    translation_square = (gauge_swap - s.eye(2)).T * (gauge_swap - s.eye(2))
    potential_translation_sum += s.trace(translation_square * thermal_weight)
    kinetic_translation_sum += s.trace(translation_square * kinetic_weight)
    commutator_square_sum += s.trace(commutator.T * commutator * thermal_weight)
    max_relative = max(max_relative, relative_norm)
    max_relative_shifted = max(max_relative_shifted, shifted_relative_norm)

verify("complete_occupation_accounting", occupations == list(range(64)))
verify("complete_occupation_accounting", 2 * len(occupations) == 128)
verify("complete_thermal_sums", partition > 0)
verify("complete_thermal_sums", commutator_square_sum == polar_square_sum)
verify("complete_thermal_sums", polar_square_sum <= (
    max_relative ** 2 + max_relative_shifted ** 2) * partition)
potential_norm_squared = potential_translation_sum / partition
kinetic_norm_squared = kinetic_translation_sum / partition
polar_bound_squared = max_relative ** 2 + max_relative_shifted ** 2
remaining = potential_norm_squared - kinetic_norm_squared - polar_bound_squared
verify("complete_thermal_triangle_bound", remaining <= 0 or
       remaining ** 2 <= 4 * kinetic_norm_squared * polar_bound_squared)


# Full spatial clover under an ordinary constant translation of the
# remote bond.  The whole clover is transported; no generator depending
# on another bond is substituted into the full-kinetic commutation step.
pauli = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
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
links = {}
for site in product(range(5), repeat=4):
    for direction in range(4):
        choice = (sum((a + 1) * value for a, value in enumerate(site))
                  + 2 * direction) % 6
        cosine, sine = ((s.Rational(3, 5), s.Rational(4, 5)) if choice < 3
                        else (s.Rational(5, 13), s.Rational(12, 13)))
        links[site, direction] = cosine * s.eye(2) + s.I * sine * pauli[choice % 3]
verify("full_original_link_array", len(links) == 4 * 5 ** 4)


def move(site, direction, step):
    result = list(site)
    result[direction] = (result[direction] + step) % 5
    return tuple(result)


def leaf(array, site, steps):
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


def clover_leaves(array, site, i, j):
    paths = [
        [(i, 1), (j, 1), (i, -1), (j, -1)],
        [(j, 1), (i, -1), (j, -1), (i, 1)],
        [(i, -1), (j, -1), (i, 1), (j, 1)],
        [(j, -1), (i, 1), (j, 1), (i, -1)],
    ]
    return [leaf(array, site, path) for path in paths]


def full_clover(array, site, i, j):
    leaves = clover_leaves(array, site, i, j)
    return (sum((value - value.H for value, _ in leaves), s.zeros(2))
            / 8).applyfunc(s.expand)


def source_square(array, site):
    source = s.zeros(4, 12)
    square = 0
    for first, second in spatial_planes:
        curvature = full_clover(array, site, first, second)
        for color, generator in enumerate(generators):
            coefficient = s.expand(-2 * s.trace(generator * curvature))
            square += coefficient ** 2
            for spin in range(4):
                source[:, 3 * spin + color] += (
                    gamma[first] * gamma[second])[:, spin] * coefficient
    verify("complete_magnetic_spin_color", source.shape == (4, 12))
    verify("complete_magnetic_spin_color",
           s.expand(s.trace(source.H * source) - 4 * square) == 0)


base = (2, 2, 2, 2)
cosine, sine = s.Rational(3, 5), s.Rational(4, 5)
source_square(links, base)
for first, second in spatial_planes:
    varied = (move(base, second, 1), first)
    transport = links[base, second]
    original = clover_leaves(links, base, first, second)
    original_curvature = full_clover(links, base, first, second)
    transported_curvature = clean(transport.H * original_curvature * transport)
    verify("full_clover_rotation", s.expand(
        s.trace(transported_curvature.H * transported_curvature)
        - s.trace(original_curvature.H * original_curvature)) == 0)
    verify("full_four_leaf_geometry",
           [varied in visited for _, visited in original] == [True, False, False, False])
    verify("constant_translation_placement", varied != (base, second))
    for color, generator in enumerate(generators):
        changed = dict(links)
        changed[varied] = ((cosine * s.eye(2) + 2 * sine * generator)
                          * links[varied]).applyfunc(s.expand)
        verify("constant_translation_unitarity",
               clean(changed[varied].H * changed[varied]) == s.eye(2))
        new = clover_leaves(changed, base, first, second)
        transported_leaf = clean(transport.H * original[0][0] * transport)
        transported_new_leaf = clean(transport.H * new[0][0] * transport)
        verify("full_four_leaf_geometry", clean(
            transported_new_leaf
            - transported_leaf * (cosine * s.eye(2) - 2 * sine * generator)) == s.zeros(2))
        for index in range(1, 4):
            verify("full_four_leaf_geometry", new[index][0] == original[index][0])
        trace = s.trace(generator * transported_leaf)
        scalar = s.trace(transported_leaf) / 2
        verify("ordinary_shift_leaf_trace", s.expand(
            s.trace(generator * transported_new_leaf) - cosine * trace - sine * scalar) == 0)
        new_curvature = full_clover(changed, base, first, second)
        transported_new_curvature = clean(transport.H * new_curvature * transport)
        change = s.expand(-2 * s.trace(generator * (
            transported_new_curvature - transported_curvature)))
        verify("ordinary_shift_complete_clover", s.expand(
            change + ((cosine - 1) * trace + sine * scalar) / 2) == 0)
        verify("one_leaf_uniform_difference", s.simplify(change ** 2) <= (1 - cosine) / 2)
        reconstructed = sum((-2 * s.trace(g * transported_new_curvature) * g
                             for g in generators), s.zeros(2))
        verify("all_three_clover_colors",
               clean(reconstructed - transported_new_curvature) == s.zeros(2))
        source_square(changed, base)


# Exact all-parameter and threshold budgets; the logarithmic upper
# constants are established by rational lower Taylor sums for exp.
for exponent, target in [(2, Fraction(13, 2)), (8, 1536), (11, 36864), (5, 128)]:
    verify("strict_logarithm_bounds",
           sum(Fraction(exponent ** degree, factorial(degree))
               for degree in range(41)) > target)
crude_moment_at_128 = (Fraction(39, 2) + 6 * 2 + 3 * 8 + Fraction(9, 2) * 5
                      + Fraction(49 + 3 * 11 + 9 * 5, 35)) / 3
verify("thermal_moment_constants", crude_moment_at_128 < Fraction(82, 3))
verify("thermal_moment_constants", Fraction(82, 3 * 128) < Fraction(1, 4))
verify("thermal_moment_constants",
       (Fraction(9, 2) + Fraction(9, 35)) / 3 == Fraction(111, 70))
verify("thermal_moment_constants", Fraction(13, 2) > Fraction(111, 70))
verify("thermal_moment_constants", 46 + Fraction(3, 2) + Fraction(3, 2) == 49)
verify("thermal_moment_constants", 24 * 1536 == 36864)
verify("thermal_moment_constants", 18 + Fraction(3, 2) == Fraction(39, 2))
verify("thermal_moment_constants", Fraction(4, 13) * 3 * Fraction(1, 16384)
       == Fraction(3, 53248))
verify("fixed_shift_constants", (1 + Fraction(12, 128)) / 32 == Fraction(35, 1024))
verify("fixed_shift_constants", Fraction(7, 5) ** 2 <= 2)
verify("fixed_shift_constants", 6 <= Fraction(5, 2) ** 2)
verify("fixed_shift_constants", Fraction(3, 8) * Fraction(5, 7) == Fraction(15, 56))
verify("fixed_shift_constants",
       Fraction(5, 2) * Fraction(35, 1024 - 35) == Fraction(175, 1978))
verify("fixed_shift_constants", Fraction(15, 56) + Fraction(175, 1978) < Fraction(3, 8))
verify("commutator_constants", Fraction(1, 2) - Fraction(1, 48) >= Fraction(1, 3))
verify("commutator_constants", Fraction(3, 2) * Fraction(1, 3) * Fraction(3, 4)
       - Fraction(1, 2) * Fraction(3, 8) == Fraction(3, 16))
verify("commutator_constants", (Fraction(3, 16) / (2 * Fraction(3, 8))) ** 2
       == Fraction(1, 16))
verify("commutator_constants", Fraction(1, 32 ** 2 * 16) == Fraction(1, 16384))

print(json.dumps({"status": "passed", "checks": dict(sorted(checks.items())),
                  "total": sum(checks.values()),
                  "scope": "all 64 occupations, full clovers, exact polar placement and constants"},
                 indent=2))
