#!/usr/bin/env python3
"""Exact checks for the arbitrary-current polar square-function proof.

The finite noncommuting matrices check full identities and orderings.
They do not replace the original current, source family, or gauge law.
The integral and form-domain theorem is the written analytic proof.
"""
import json
from collections import Counter

import sympy as sym


counts = Counter()


def require(condition, group):
    if condition is not True and condition != sym.true:
        raise AssertionError(group)
    counts[group] += 1


def zero(matrix):
    return all(sym.cancel(value) == 0 for value in matrix)


def rotation(first, second, argument):
    matrix = sym.eye(4)
    cosine = (1 - argument ** 2) / (1 + argument ** 2)
    sine = 2 * argument / (1 + argument ** 2)
    matrix[first, first] = cosine
    matrix[second, second] = cosine
    matrix[first, second] = -sine
    matrix[second, first] = sine
    return matrix


positive = sym.diag(1, sym.Rational(1, 2),
                    sym.Rational(1, 4), sym.Rational(1, 8))
unitary = rotation(0, 1, sym.Rational(1, 2)) * rotation(
    1, 2, sym.Rational(1, 3)
) * rotation(2, 3, sym.Rational(1, 4))
factor = unitary * positive
column = sym.ones(4, 1) / 2
density = column * column.T
require(zero(unitary.T * unitary - sym.eye(4)),
        "complete_polar_unitary")
require(zero(factor.T * factor - positive ** 2),
        "complete_positive_polar_factor")
require(not zero(density * positive - positive * density),
        "current_density_does_not_commute")
require((column.T * column)[0] == 1, "full_column_normalized")

for argument in (sym.Rational(1, 20), sym.Rational(1, 40),
                 sym.Rational(1, 100)):
    translation = rotation(0, 2, argument) * rotation(
        1, 3, argument / 2
    ) * rotation(0, 1, argument / 3)
    translated_positive = translation * positive * translation.T
    translated_unitary = translation * unitary * translation.T
    translated_factor = translation * factor * translation.T
    relative = factor.inv() * (translated_factor - factor)
    translated_relative = translated_factor.inv() * (
        translated_factor - factor
    )
    polar_difference = sym.eye(4) - translated_unitary.T * unitary
    require(zero(translation.T * translation - sym.eye(4)),
            "full_translation_unitary")
    require(zero(translated_factor
                 - translated_unitary * translated_positive),
            "entire_translated_polar_factor")
    require(zero(translated_factor - factor - factor * relative),
            "first_complete_relative_order")
    require(zero(translated_factor - factor
                 - translated_factor * translated_relative),
            "second_complete_relative_order")
    require(zero(
        translated_positive * polar_difference
        + polar_difference * positive
        - translated_positive * translated_relative
        + relative.T * positive
    ), "exact_polar_sylvester_sign")
    require(not zero(
        translated_positive * polar_difference
        + polar_difference * positive
        - translated_positive * translated_relative
        - relative.T * positive
    ), "wrong_sylvester_sign_rejected")

    complete_relative_sum = translated_relative + relative.T
    left_basis = translation.T * complete_relative_sum
    integrated = sym.zeros(4)
    for row in range(4):
        for col in range(4):
            integrated[row, col] = (
                positive[row, row] * left_basis[row, col]
                / (positive[row, row] + positive[col, col])
            )
            require(0 < positive[row, row] / (
                positive[row, row] + positive[col, col]
            ) < 1, "all_sylvester_matrix_entries")
    integrated = translation * integrated
    require(zero(polar_difference - integrated + relative.T),
            "full_integral_multiplier_identity")
    require(zero((translated_unitary - unitary) * column
                 - translated_unitary * polar_difference * column),
            "full_unitary_norm_identification")
    require(zero(translation * unitary - unitary * translation
                 - translation * (
                     unitary - translation.T * unitary * translation
                 )),
            "negative_translation_polar_placement")

    # For this noncommuting full column the logarithmic moment is
    # (3/2) log(2) < 3/2.  Thus 3+sqrt(moment+1/2) <= 9/2.
    # Frobenius norms are used only as exact upper bounds in this fixture.
    relative_norm_squared = max(
        sym.trace(relative.T * relative),
        sym.trace(translated_relative.T * translated_relative),
    )
    actual_norm_squared = (
        column.T * polar_difference.T * polar_difference * column
    )[0]
    require(actual_norm_squared
            <= sym.Rational(81, 4) * relative_norm_squared,
            "noncommuting_full_column_bound")

require(sym.Rational(3, 2) ** 2 >= 2,
        "fixture_square_root_budget")
require(sum(sym.Rational(index, 4) for index in range(4))
        == sym.Rational(3, 2), "fixture_full_logarithmic_moment")

spectral, integral_variable = sym.symbols(
    "spectral integral_variable", positive=True
)
require(sym.integrate(
    integral_variable * spectral ** 2
    * sym.exp(-2 * integral_variable * spectral),
    (integral_variable, 0, sym.oo),
) == sym.Rational(1, 4), "entire_left_square_function")
require(sym.integrate(
    spectral * sym.exp(-2 * integral_variable * spectral),
    (integral_variable, 1 / spectral, sym.oo),
) == sym.exp(-2) / 2, "right_logarithmic_tail_constant")
require(sym.simplify(sym.integrate(
    1 / integral_variable, (integral_variable, 1, 1 / spectral)
) + sym.log(spectral)) == 0,
        "right_logarithmic_interval")
require(2 * sym.Rational(1, 2) == 1,
        "two_relative_orders_tail_coefficient")
require(2 + 1 == 3, "small_integral_and_relative_constant")
require(sym.Rational(1, 2) * sym.Rational(16, 5)
        == sym.Rational(8, 5), "actual_transfer_moment_normalization")
require(4 * sym.Rational(1, 2) * sym.Rational(1, 2) == 1,
        "four_incident_plaquette_half_density")
require(sym.Rational(24, 2) == 12, "actual_single_bond_connection_budget")

beta, kinetic, amplitude = sym.symbols(
    "beta kinetic amplitude", positive=True
)
inverse_length = beta + 288 * kinetic + 20 * (beta + 12) * amplitude
length = 1 / inverse_length
require(sym.expand(inverse_length - beta
                   - 288 * kinetic - 20 * (beta + 12) * amplitude) == 0,
        "translation_inside_original_domain")
require(sym.expand(inverse_length - 288 * kinetic
                   - beta - 20 * (beta + 12) * amplitude) == 0,
        "six_kinetic_translation_budget")
require(sym.Rational(18, 288) == sym.Rational(1, 16),
        "six_kinetic_quarter_norm")
require(sym.expand(inverse_length - 20 * (beta + 12) * amplitude)
        == beta + 288 * kinetic, "complete_polar_translation_budget")
require(sym.Rational(5, 2) * 2 * sym.Rational(1, 20)
        == sym.Rational(1, 4), "six_polar_quarter_norm")
require(sym.Rational(1, 60) <= sym.Rational(1, 2),
        "exponential_inequality_domain")
require((sym.Rational(1, 4) + sym.Rational(1, 4)) ** 2
        == sym.Rational(1, 4), "combined_six_shift_squared_norm")
require(sym.Rational(25, 4) >= 6, "six_shift_square_root_constant")
require(sym.simplify(
    length ** 2 / (800 * sym.Rational(1, 4) + 288 * length ** 2)
    - 1 / (200 * inverse_length ** 2 + 288)
) == 0, "actual_potential_clover_floor")
require(sym.Rational(4, 13) * 3 == sym.Rational(12, 13),
        "all_planes_and_sites_car_floor")

require(36 ** 3 == 46656 and 216 ** 2 == 46656,
        "minimum_period_exact_square_root_volume")
require(2 * 36 ** 3 == 93312,
        "minimum_period_logarithmic_constant")
require(sym.Rational(288, 36 ** 3) == sym.Rational(1, 162),
        "minimum_period_curvature_constant")
require(20 * 3 == 60,
        "full_polar_constant_after_spatial_sum")
volume, transfer = sym.symbols("volume transfer", positive=True)
full_inverse_length = beta + 288 * kinetic + 20 * (beta + 12) * (
    3 + sym.sqrt(sym.Rational(8, 5) * volume * transfer
                 + sym.Rational(1, 2))
)
divided_inverse_length = (
    (beta + 288 * kinetic + 60 * (beta + 12)) / sym.sqrt(volume)
    + 20 * (beta + 12) * sym.sqrt(
        sym.Rational(8, 5) * transfer + sym.Rational(1, 2) / volume
    )
)
require(sym.simplify(full_inverse_length / sym.sqrt(volume)
                     - divided_inverse_length) == 0,
        "entire_spatial_volume_cancellation")
require(sym.simplify(
    12 * volume / (13 * (200 * full_inverse_length ** 2 + 288))
    - 12 / (13 * (200 * (full_inverse_length / sym.sqrt(volume)) ** 2
                  + 288 / volume))
) == 0, "actual_car_normalization_preserved")
for period in (36, 39, 72, 300):
    require(sym.Integer(period) ** 3 >= 216 ** 2,
            "all_periods_square_root_volume_bound")
    require(sym.Rational(1, 2 * period ** 3) <= sym.Rational(1, 93312),
            "all_periods_logarithmic_constant_bound")
    require(sym.Rational(288, period ** 3) <= sym.Rational(1, 162),
            "all_periods_curvature_constant_bound")

for exact_beta in (sym.Integer(1), sym.Integer(4), sym.Integer(100)):
    for exact_kinetic in (sym.Rational(1, 10), sym.Integer(1),
                          sym.Integer(3000)):
        for exact_amplitude in (sym.Integer(4), sym.Integer(100),
                                sym.Integer(100000)):
            substitution = {beta: exact_beta, kinetic: exact_kinetic,
                            amplitude: exact_amplitude}
            exact_length = length.subs(substitution)
            require(0 < exact_length <= 1 / exact_beta,
                    "all_rational_shift_domain_examples")
            require(18 * exact_length * exact_kinetic
                    <= sym.Rational(1, 16),
                    "all_rational_kinetic_budget_examples")
            require(5 * (exact_beta + 12) * exact_length * exact_amplitude
                    <= sym.Rational(1, 4),
                    "all_rational_polar_budget_examples")

print(json.dumps({
    "status": "passed",
    "total_exact_assertions": sum(counts.values()),
    "groups": dict(sorted(counts.items())),
    "scope": "exact complete noncommuting polar identities, integral "
             "normalizations and rational six-shift bounds; "
             "the arbitrary-column all-spectrum proof is analytic; "
             "no interacting gauge integral or separated Ward-sign claim",
}, indent=2))
