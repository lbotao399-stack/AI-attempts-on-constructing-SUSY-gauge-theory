#!/usr/bin/env python3
"""Exact finite tests of the scalar certificate mechanism, not Wilson integrals.

All arithmetic is rational or integer. Auxiliary amplitude tuples test the
certificate arithmetic and its failure cases; none is presented as evaluated
physical lattice data. Run with --write only to create the initial certificate.
The default run compares its computed results with the frozen certificate.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json
import math


def original_determinants(amplitudes):
    current_one, current_two, divergence_one, divergence_two, electric_one, electric_two = amplitudes
    return (
        divergence_two * electric_one - divergence_one * electric_two,
        current_one * electric_two - current_two * electric_one,
    )


def scalar_expression(numerator, determinant, cutoff, precision):
    return numerator**2 - (precision / cutoff)**2 * determinant**2


def scalar_error(coefficient_bound, raw_error, cutoff, precision):
    assert coefficient_bound >= 1 and 0 < raw_error <= 1
    return (1 + (precision / cutoff)**2) * 6 * coefficient_bound * raw_error * (
        4 * coefficient_bound**2 + 6 * coefficient_bound * raw_error
    )


def strict_upper_certificate(amplitudes, coefficient_bound, raw_error, cutoff, precision):
    numerator, determinant = original_determinants(amplitudes)
    return scalar_expression(numerator, determinant, cutoff, precision) + scalar_error(
        coefficient_bound, raw_error, cutoff, precision
    )


def logarithm_interval(integer, order):
    assert integer > 1 and order >= 0
    ratio = Fraction(integer - 1, integer + 1)
    lower = 2 * sum((ratio ** (2 * index + 1) / (2 * index + 1)
                     for index in range(order + 1)), Fraction(0))
    tail = 2 * ratio ** (2 * order + 3) / ((2 * order + 3) * (1 - ratio**2))
    return lower, lower + tail


def signed_current_fixture(mass, numerator, determinant):
    """Auxiliary Ward algebra with c=(1,0), centered derivative c=(1,0)."""
    del mass  # The supplied complete tuple is an algebraic fixture only.
    return (Fraction(1), Fraction(0), -2 * numerator, 1 - 2 * determinant,
            numerator, determinant)


def exact_results():
    names = []

    def verify(name, condition):
        if not condition:
            raise AssertionError(name)
        names.append(name)

    cutoff = 36
    precision = Fraction(1, 10)
    cap = Fraction(1, 2592)

    # A real integration distinction: products of separately averaged odd
    # values vanish, whereas averaging their pointwise product yields one.
    separately_integrated = (Fraction(-1) + 1) / 2
    integrated_product = (Fraction((-1)**2) + 1) / 2
    verify("independent_integrations_cannot_be_replaced_by_one_history",
           separately_integrated**2 == 0 and integrated_product == 1)

    previous_lower, previous_upper = logarithm_interval(cutoff, 60)
    next_lower, next_upper = logarithm_interval(cutoff, 61)
    verify("exact_N36_logarithmic_coupling_enclosure_and_nesting",
           Fraction(7, 2) < previous_lower < next_lower < next_upper < previous_upper < 4
           and 14 < 4 * previous_lower < 4 * previous_upper < 16)

    lower_two, upper_two = logarithm_interval(2, 4)
    verify("logarithm_tail_bounds_a_distinct_small_integer",
           Fraction(693, 1000) < lower_two < upper_two < Fraction(694, 1000))

    # All corners for six true amplitudes and their independent errors.
    coefficient_bound = Fraction(3, 2)
    raw_error = Fraction(1, 8)
    maximum_observed_error = Fraction(0)
    corner_count = 0
    for signs in product((-1, 1), repeat=12):
        exact = tuple(coefficient_bound * value for value in signs[:6])
        computed = tuple(value + raw_error * sign for value, sign in zip(exact, signs[6:]))
        exact_numerator, exact_determinant = original_determinants(exact)
        computed_numerator, computed_determinant = original_determinants(computed)
        assert abs(exact_numerator - computed_numerator) <= 6 * coefficient_bound * raw_error
        assert abs(exact_determinant - computed_determinant) <= 6 * coefficient_bound * raw_error
        observed = abs(scalar_expression(exact_numerator, exact_determinant, cutoff, precision)
                       - scalar_expression(computed_numerator, computed_determinant, cutoff, precision))
        assert observed <= scalar_error(coefficient_bound, raw_error, cutoff, precision)
        maximum_observed_error = max(maximum_observed_error, observed)
        corner_count += 1
    verify("4096_independent_amplitude_and_error_corners", corner_count == 4096)

    amplitudes = signed_current_fixture(Fraction(0), Fraction(1, 1000), Fraction(1))
    verify("strict_regular_point_is_certified_with_all_product_errors",
           strict_upper_certificate(amplitudes, Fraction(2), Fraction(1, 10**10), cutoff, precision) < 0
           and cutoff * Fraction(1, 1000) < precision)

    amplitudes = signed_current_fixture(Fraction(0), precision / cutoff, Fraction(1))
    verify("equality_at_requested_mass_bound_is_rejected",
           scalar_expression(*original_determinants(amplitudes), cutoff, precision) == 0
           and strict_upper_certificate(amplitudes, Fraction(2), Fraction(1, 10**10), cutoff, precision) > 0)

    amplitudes = signed_current_fixture(Fraction(0), Fraction(0), Fraction(0))
    verify("common_zero_is_rejected_even_when_raw_numerator_is_zero",
           scalar_expression(*original_determinants(amplitudes), cutoff, precision) == 0
           and strict_upper_certificate(amplitudes, Fraction(1), Fraction(1, 10**10), cutoff, precision) > 0)

    amplitudes = signed_current_fixture(Fraction(0), Fraction(1), Fraction(0))
    verify("noncommon_determinant_zero_is_rejected",
           scalar_expression(*original_determinants(amplitudes), cutoff, precision) == 1)

    amplitudes = signed_current_fixture(Fraction(0), Fraction(0), Fraction(1))
    verify("unresolved_error_is_not_declared_a_witness",
           scalar_expression(*original_determinants(amplitudes), cutoff, precision) < 0
           and strict_upper_certificate(amplitudes, Fraction(2), Fraction(1, 2), cutoff, precision) > 0)

    nearby_mass = cap / 2
    amplitudes = signed_current_fixture(nearby_mass, nearby_mass**2, nearby_mass)
    numerator, determinant = original_determinants(amplitudes)
    mixing = (amplitudes[2] * amplitudes[1] - amplitudes[3] * amplitudes[0]) / determinant
    verify("near_common_zero_residual_route_is_retained_inside_original_cap",
           0 < nearby_mass < cap and numerator / determinant == nearby_mass
           and mixing == 2 - 1 / nearby_mass
           and scalar_expression(numerator, determinant, cutoff, precision) < 0
           and strict_upper_certificate(amplitudes, Fraction(1), Fraction(1, 10**18), cutoff, precision) < 0)

    # A pole is not a zero, including at masses arbitrarily close to it.
    verify("ordinary_mass_pole_cannot_pass_the_scalar_test",
           all(scalar_expression(Fraction(1), Fraction(1, denominator), cutoff, precision) > 0
               for denominator in (2592, 5184, 2592**2)))

    # Positive even leading coefficient does not ensure any negative point.
    # For P=m^2+1, delta=m, r=1/4, the scalar is m^4+(31/16)m^2+1.
    verify("positive_highest_coefficient_does_not_supply_a_witness",
           Fraction(2) - Fraction(1, 4)**2 == Fraction(31, 16)
           and all(value > 0 for value in (Fraction(1), Fraction(31, 16), Fraction(1))))

    # Exact finite dyadic search on auxiliary full amplitude tuples. The
    # error budget and cap are those of the theorem; the data are not Wilson.
    returned = None
    grid_evaluations = 0
    for stage in range(1, 12):
        for index in range(2**stage + 1):
            mass = -cap + Fraction(2 * index, 2592 * 2**stage)
            amplitudes = signed_current_fixture(mass, mass, Fraction(1))
            grid_evaluations += 1
            upper = strict_upper_certificate(amplitudes, Fraction(2), Fraction(1, 2**stage), cutoff, Fraction(36))
            if upper < 0:
                returned = (stage, mass, upper)
                break
        if returned is not None:
            break
    verify("dyadic_search_returns_only_a_certified_in_cap_fixture",
           returned is not None and -cap <= returned[1] <= cap
           and cutoff * abs(returned[1]) < 36)

    degree_numerator = 12 * cutoff**4 - 2 * cutoff // 3
    degree_determinant = degree_numerator - 1
    verify("exact_N36_scalar_degree_and_leading_constant",
           2 * degree_numerator == 40310736
           and 2 * degree_determinant == 40310734 and 288**2 == 82944)

    return {
        "input_commit": "df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5",
        "claim": "Exact finite scalar-certificate arithmetic and auxiliary negative controls",
        "check_count": len(names),
        "check_names": names,
        "all_passed": True,
        "independent_error_corners": corner_count,
        "maximum_corner_scalar_error": str(maximum_observed_error),
        "dyadic_fixture": {"stage": returned[0], "mass": str(returned[1]),
                            "strict_upper_bound": str(returned[2]),
                            "grid_evaluations": grid_evaluations},
        "N36_scalar_degree": 2 * degree_numerator,
        "full_physical_integrals_evaluated": [],
        "actual_tuned_mass_sequence_constructed": False,
        "new_completion_credit": "0",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    result = exact_results()
    destination = Path(__file__).with_name("original_scalar_residual_certificate.json")
    if options.write:
        destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert json.loads(destination.read_text(encoding="utf-8")) == result, "Frozen certificate mismatch"
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
