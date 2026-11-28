#!/usr/bin/env python3
"""Exact finite normalization checks; no full physical integral is evaluated."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json


def quaternion_product(left, right):
    scalar = left[0] * right[0] - sum(left[i] * right[i] for i in (1, 2, 3))
    return (scalar,
            left[0] * right[1] + left[1] * right[0] + left[2] * right[3] - left[3] * right[2],
            left[0] * right[2] + left[2] * right[0] + left[3] * right[1] - left[1] * right[3],
            left[0] * right[3] + left[3] * right[0] + left[1] * right[2] - left[2] * right[1])


def rational_unit_link(beta, axis, sign):
    # Its exact angle is 2 arctan(1/(8 beta)), at most1/(4 sqrt(beta))
    # for beta>=1. This analytic fact is proved by integrating1/(1+t^2)<=1.
    parameter = Fraction(1, 8 * beta)
    entries = [Fraction(1) - parameter**2, Fraction(0), Fraction(0), Fraction(0)]
    entries[axis] = 2 * sign * parameter
    return tuple(value / (1 + parameter**2) for value in entries)


def whole_rectangle_floor(cutoff):
    if type(cutoff) is not int or cutoff < 36 or cutoff % 3:
        raise ValueError("Cutoff outside the stated conditioning rectangle")
    return {
        "base_numerator": 2591**6,
        "base_denominator": 27 * 2592**6 * 576**4 * (4 * cutoff)**6,
        "exponent": cutoff**4,
    }


def exact_results():
    checks = []

    def verify(name, condition):
        if not condition:
            raise AssertionError(name)
        checks.append({"name": name, "passed": True})

    verify("normalized_Haar_volume_constant",
           Fraction(25, 216) - Fraction(1, 9) == Fraction(1, 216)
           and 9 * 4**3 == 576)

    # Exact noncommuting SU(2) products, all four independent link axes/signs.
    plaquette_cases = 0
    noncommuting_cases = 0
    maximum_action = Fraction(0)
    for beta in (1, 4, 36):
        for axes in product((1, 2, 3), repeat=4):
            for signs in product((-1, 1), repeat=4):
                links = [rational_unit_link(beta, axis, sign) for axis, sign in zip(axes, signs)]
                assert all(sum(value**2 for value in link) == 1 for link in links)
                plaquette = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
                for link in links:
                    plaquette = quaternion_product(plaquette, link)
                assert sum(value**2 for value in plaquette) == 1
                action = beta * (1 - plaquette[0])
                assert 0 <= action <= Fraction(1, 2)
                maximum_action = max(maximum_action, action)
                plaquette_cases += 1
                if quaternion_product(links[0], links[1]) != quaternion_product(links[1], links[0]):
                    noncommuting_cases += 1
    verify("3888_exact_ordered_SU2_plaquette_cases",
           plaquette_cases == 3888 and noncommuting_cases == 2592)

    verify("all_link_and_plaquette_exponents",
           Fraction(3, 2) * 4 == 6 and Fraction(1, 2) * 6 == 3
           and 576**4 == 110075314176
           and 27 * 576**4 == 2972033482752)

    # Exact premises for logarithmic comparison, with analytic monotonicity
    # supplied by the proof; neither log nor exp is rounded by this checker.
    verify("strict_improvement_at_beta_four_and_monotone_derivative",
           Fraction(8, 3)**7 > 576 and Fraction(8, 3)**3 > 16
           and 48 - 3 - 4 * 7 - 6 * Fraction(3, 2) == 8
           and 12 - Fraction(6, 4) == Fraction(21, 2))

    universal_ratio = Fraction(2591**6 * 2**63,
                              27 * 2592**6 * 576**4 * 4**6)
    verify("whole_rectangle_rational_floor_dominates_simple_floor",
           universal_ratio > 1 and 6 + 40 + 5 + 12 == 63)

    first = whole_rectangle_floor(36)
    verify("exact_N36_full_partition_floor_exponents",
           first["exponent"] == 1679616
           and 36**6 == 2**12 * 3**12
           and (63 + 12) * first["exponent"] == 125971200
           and 12 * first["exponent"] == 20155392)

    rejected = []
    for invalid in (0, 12, 35, 37, Fraction(36), True):
        try:
            whole_rectangle_floor(invalid)
        except ValueError:
            rejected.append(str(invalid))
    verify("cutoff_domain_is_enforced", len(rejected) == 6)

    # An exact negative control: restricting a signed integral can increase it.
    signed_total = Fraction(2, 2) - Fraction(1, 2)
    restricted_positive_part = Fraction(2, 2)
    verify("signed_integral_must_not_be_restricted_directly",
           0 < signed_total < restricted_positive_part)

    return {
        "input_commit": "47c86c54fef029f2fd68d024d02c39a605bd7459",
        "claim": "Exact finite constants, full link products, domain and signed-normalization controls",
        "declared_grouped_checks": len(checks),
        "checks": checks,
        "status": "passed",
        "exact_plaquette_cases_inside_one_group": plaquette_cases,
        "noncommuting_cases_inside_that_group": noncommuting_cases,
        "maximum_fixture_plaquette_action": str(maximum_action),
        "N36_rational_floor_factorization": first,
        "N36_simpler_floor_denominator_factorization": {"2": 125971200, "3": 20155392},
        "full_N36_integral_evaluated": False,
        "physical_tuned_mass_established": False,
        "new_completion_credit": "0",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    arguments = parser.parse_args()
    result = exact_results()
    destination = Path(__file__).with_name("signed_partition_floor_certificate.json")
    if arguments.write:
        destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert result == json.loads(destination.read_text(encoding="utf-8")), "Frozen certificate mismatch"
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
