#!/usr/bin/env python3
"""Independent finite checks of quotient and inverse-free density contacts.

These are finite algebra fixtures, not the interacting Wilson integral,
an asymptotic estimate, a determinant margin, or a scored leaf.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import platform

import sympy as sp


HERE = Path(__file__).resolve().parent


def exact_string(value):
    return str(sp.cancel(value))


def quotient_checks():
    parameter = sp.Symbol("parameter", real=True)
    point = sp.Rational(1, 3)
    weights = [
        2 + parameter + parameter**2,
        3 - parameter + 2 * parameter**2,
        5 + 2 * parameter + parameter**2,
        7 - 3 * parameter + parameter**2,
    ]
    source = [
        1 + parameter + parameter**2,
        -2 + 3 * parameter,
        4 - parameter**2,
        -3 + parameter + 2 * parameter**2,
    ]
    other_source = [2 - parameter, -1 + parameter**2, 3 + 2 * parameter, 1 - 2 * parameter]
    partition = sum(weights)
    mean_expression = sum(w * f for w, f in zip(weights, source)) / partition
    mean_other_expression = sum(w * f for w, f in zip(weights, other_source)) / partition
    point_weights = [w.subs(parameter, point) for w in weights]
    assert all(w > 0 for w in point_weights)

    def jet(functions, order=0):
        return [sp.diff(f, parameter, order).subs(parameter, point) for f in functions]

    def mean(values):
        return sp.cancel(sum(w * f for w, f in zip(point_weights, values)) / sum(point_weights))

    def product(left, right):
        return [a * b for a, b in zip(left, right)]

    def covariance(left, right):
        return sp.cancel(mean(product(left, right)) - mean(left) * mean(right))

    source_value = jet(source)
    source_first = jet(source, 1)
    source_second = jet(source, 2)
    score = [-sp.diff(w, parameter) / w for w in weights]
    score_value = jet(score)
    score_first = jet(score, 1)
    score_squared = product(score_value, score_value)
    first = sp.diff(mean_expression, parameter).subs(parameter, point)
    second = sp.diff(mean_expression, parameter, 2).subs(parameter, point)
    normalizer_contact = mean(source_value) * mean(score_value)
    third_cumulant = sp.cancel(
        mean(product(source_value, score_squared))
        - mean(source_value) * mean(score_squared)
        - 2 * mean(product(source_value, score_value)) * mean(score_value)
        + 2 * mean(source_value) * mean(score_value)**2
    )
    second_contact = sp.cancel(
        2 * covariance(source_first, score_value)
        + covariance(source_value, score_first)
        - third_cumulant
    )
    assert sp.cancel(first - mean(source_first) + covariance(source_value, score_value)) == 0
    assert sp.cancel(mean(source_second) - second - second_contact) == 0
    assert normalizer_contact != 0
    assert second_contact != 0
    assert sp.cancel(
        sp.diff(partition, parameter).subs(parameter, point) / partition.subs(parameter, point)
        + mean(score_value)
    ) == 0

    # A separated source may have a nonzero conditional-mean derivative.
    remote_source = [sp.Integer(2), sp.Integer(-1), sp.Integer(3), sp.Integer(1)]
    remote_expression = sum(w * f for w, f in zip(weights, remote_source)) / partition
    remote_derivative = sp.diff(remote_expression, parameter).subs(parameter, point)
    assert sp.cancel(remote_derivative + covariance(remote_source, score_value)) == 0
    assert remote_derivative != 0
    product_derivative = sp.diff(mean_expression * mean_other_expression, parameter).subs(parameter, point)
    assert sp.cancel(product_derivative - (
        mean(jet(source, 1)) - covariance(jet(source), score_value)
    ) * mean(jet(other_source)) - mean(jet(source)) * (
        mean(jet(other_source, 1)) - covariance(jet(other_source), score_value)
    )) == 0

    # A different representative simultaneously permutes all lift data.
    for permutation in ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)):
        permuted_partition = sum(weights[index] for index in permutation)
        permuted_mean = sum(weights[index] * source[index] for index in permutation) / permuted_partition
        assert sp.cancel(permuted_partition - partition) == 0
        for order in range(3):
            assert sp.cancel(sp.diff(permuted_mean - mean_expression, parameter, order)) == 0

    return {
        "name": "four_lift_quotient_partition_and_second_contact",
        "positive_lift_weights": [exact_string(w) for w in point_weights],
        "partition": exact_string(partition.subs(parameter, point)),
        "partition_log_derivative": exact_string(-mean(score_value)),
        "omitted_normalizer_contact": exact_string(normalizer_contact),
        "remote_mean_derivative": exact_string(remote_derivative),
        "second_contact": exact_string(second_contact),
        "representative_permutations_checked": 3,
        "passed": True,
    }


def grassmann_checks():
    parameter = sp.Symbol("parameter", real=True)
    top = (1 << 6) - 1

    def add(*polynomials):
        result = {}
        for polynomial in polynomials:
            for mask, coefficient in polynomial.items():
                result[mask] = result.get(mask, 0) + coefficient
        return {mask: sp.expand(coefficient) for mask, coefficient in result.items() if sp.expand(coefficient) != 0}

    def multiply(left, right):
        result = {}
        for first_mask, first_coefficient in left.items():
            for second_mask, second_coefficient in right.items():
                if first_mask & second_mask:
                    continue
                swaps = sum(
                    (second_mask & ((1 << index) - 1)).bit_count()
                    for index in range(6) if first_mask & (1 << index)
                )
                mask = first_mask | second_mask
                result[mask] = result.get(mask, 0) + (-1)**swaps * first_coefficient * second_coefficient
        return {mask: sp.expand(coefficient) for mask, coefficient in result.items() if sp.expand(coefficient) != 0}

    def scale(polynomial, scalar):
        return {mask: sp.expand(scalar * coefficient) for mask, coefficient in polynomial.items()}

    def derivative(polynomial):
        return {mask: sp.diff(coefficient, parameter) for mask, coefficient in polynomial.items() if sp.diff(coefficient, parameter) != 0}

    def integral(polynomial):
        return sp.expand(polynomial.get(top, 0))

    # Full antisymmetric slope, with a rank-four value at parameter zero.
    action = {}
    for first in range(6):
        for second in range(first + 1, 6):
            constant = 2 if (first, second) == (0, 1) else 3 if (first, second) == (2, 3) else 0
            slope = 1 + first + 2 * second
            action[(1 << first) | (1 << second)] = constant + slope * parameter
    square = multiply(action, action)
    cube = multiply(square, action)
    density = add({0: sp.Integer(1)}, scale(action, -1), scale(square, sp.Rational(1, 2)), scale(cube, -sp.Rational(1, 6)))
    first_source = {1: 1 + parameter, 4: 2 - parameter, 16: parameter**2}
    second_source = {2: 2 + parameter, 8: 1 - parameter, 32: 3 * parameter}
    differentiated_action = derivative(action)
    order_results = []
    for first, second in ((first_source, second_source), (second_source, first_source)):
        ordered_pair = multiply(first, second)
        left = sp.diff(integral(multiply(density, ordered_pair)), parameter)
        source_contacts = integral(multiply(density, add(multiply(derivative(first), second), multiply(first, derivative(second)))))
        density_contact = -integral(multiply(density, multiply(ordered_pair, differentiated_action)))
        assert sp.expand(left - source_contacts - density_contact) == 0
        assert density_contact != 0
        assert source_contacts != 0
        order_results.append({
            "density_derivative_at_one_third": exact_string(left.subs(parameter, sp.Rational(1, 3))),
            "source_contacts_at_one_third": exact_string(source_contacts.subs(parameter, sp.Rational(1, 3))),
            "four_gluino_contact_at_one_third": exact_string(density_contact.subs(parameter, sp.Rational(1, 3))),
        })
    for key in order_results[0]:
        assert Fraction(order_results[0][key]) == -Fraction(order_results[1][key])

    # At the kernel stratum no vacuum Pfaffian or inserted cofactor is divided out.
    kernel_pair = multiply({1: sp.Integer(1)}, {2: sp.Integer(1)})
    vacuum_at_kernel = integral(density).subs(parameter, 0)
    inserted_at_kernel = integral(multiply(density, kernel_pair)).subs(parameter, 0)
    contact_at_kernel = -integral(multiply(density, multiply(kernel_pair, differentiated_action))).subs(parameter, 0)
    derivative_at_kernel = sp.diff(integral(multiply(density, kernel_pair)), parameter).subs(parameter, 0)
    assert vacuum_at_kernel == inserted_at_kernel == 0
    assert contact_at_kernel == derivative_at_kernel == 45
    return {
        "name": "six_generator_inverse_free_density_both_source_orders",
        "source_orders": order_results,
        "vacuum_at_kernel": exact_string(vacuum_at_kernel),
        "inserted_cofactor_at_kernel": exact_string(inserted_at_kernel),
        "nonzero_density_contact_at_kernel": exact_string(contact_at_kernel),
        "passed": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, default=HERE / "independent_exact_checks.json")
    args = parser.parse_args()
    groups = [quotient_checks(), grassmann_checks()]
    receipt = {
        "reviewer": "/root/adjoint_acceptance",
        "exact_check_groups": len(groups),
        "groups": groups,
        "all_passed": all(group["passed"] for group in groups),
        "interacting_compact_gauge_integral_executed": False,
        "physical_asymptotic_result": False,
        "same_mass_sign_bracket_proved": False,
        "same_mass_determinant_margin_proved": False,
        "score_increment": "0",
        "python": platform.python_version(),
    }
    args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
