#!/usr/bin/env python3
"""Exact finite conditional-partition jets, not a physical lattice integral.

The positive finite conditional law has eight center states and a
nonconstant partition. Its logarithmic weights have prescribed first
and second jets. Quotient-series division is checked independently
against the complete covariance/contact formulas.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def as_text(values):
    return {key: str(value) for key, value in values.items()}


def run():
    states = list(product((-1, 1), repeat=3))
    weights = [Fraction(2) ** first * Fraction(3) ** (first * middle)
               * Fraction(5) ** (middle * last) * Fraction(7) ** last
               for first, middle, last in states]
    assert all(weight > 0 for weight in weights)
    partition = sum(weights)
    force = [Fraction(first) + Fraction(first * middle, 2)
             + Fraction(middle, 3) for first, middle, last in states]
    force_derivative = [Fraction(first, 2) - Fraction(first * middle, 4)
                        for first, middle, last in states]

    def expectation(values):
        return sum(weight * value for weight, value in zip(weights, values)) / partition

    def covariance(first, second):
        return expectation([a * b for a, b in zip(first, second)]) - expectation(first) * expectation(second)

    force_square = [value * value for value in force]
    # w(s)=w(0) exp[-s G-s^2 H/2] is positive for every real s.
    # These are Taylor coefficients, with the factorials included.
    partition_series = [
        partition,
        -sum(weight * value for weight, value in zip(weights, force)),
        sum(weight * (square - curvature) / 2
            for weight, square, curvature in zip(weights, force_square, force_derivative)),
    ]
    assert partition_series[1] != 0
    log_partition_first = partition_series[1] / partition_series[0]
    log_partition_second = (2 * partition_series[2] / partition_series[0]
                            - log_partition_first**2)
    assert log_partition_first == -expectation(force)
    assert log_partition_second == (-expectation(force_derivative)
                                    + covariance(force, force))

    def quotient_derivatives(source, first_source, second_source):
        numerator_series = [
            sum(weight * value for weight, value in zip(weights, source)),
            sum(weight * (first - score * value)
                for weight, first, score, value in zip(weights, first_source, force, source)),
            sum(weight * (second / 2 - score * first + (square - curvature) * value / 2)
                for weight, second, score, first, square, curvature, value
                in zip(weights, second_source, force, first_source, force_square,
                       force_derivative, source)),
        ]
        quotient_series = []
        for degree in range(3):
            convolution = sum(partition_series[index] * quotient_series[degree - index]
                              for index in range(1, degree + 1))
            quotient_series.append((numerator_series[degree] - convolution) / partition_series[0])
        return quotient_series[0], quotient_series[1], 2 * quotient_series[2], numerator_series

    zero = [Fraction(0)] * len(states)
    remote_cases = {
        "one_face_character": [Fraction(last) for first, middle, last in states],
        "two_face_character": [Fraction(middle * last) for first, middle, last in states],
    }
    remote_receipts = []
    for name, source in remote_cases.items():
        mean, first, second, numerator_series = quotient_derivatives(source, zero, zero)
        assert mean == expectation(source)
        assert first == -covariance(source, force)
        expected_second = (-covariance(source, force_derivative)
                           + covariance(source, force_square)
                           - 2 * expectation(force) * covariance(source, force))
        assert second == expected_second
        assert first != 0
        wrong_frozen_partition = numerator_series[1] / partition
        assert first - wrong_frozen_partition == expectation(source) * expectation(force)
        assert first != wrong_frozen_partition
        remote_receipts.append({
            "case": name,
            **as_text({"conditional_mean": mean,
                       "first_quotient_derivative": first,
                       "negative_force_covariance": -covariance(source, force),
                       "second_quotient_derivative": second,
                       "invalid_frozen_partition_derivative": wrong_frozen_partition,
                       "nonzero_missing_partition_contact": first - wrong_frozen_partition}),
        })

    source = [Fraction(first * middle) for first, middle, last in states]
    first_source = [Fraction(first, 2) + Fraction(middle) for first, middle, last in states]
    second_source = [-value / 4 for value in source]
    mean, first, second, numerator_series = quotient_derivatives(source, first_source, second_source)
    assert first == expectation(first_source) - covariance(source, force)
    expected_second = (expectation(second_source)
                       - 2 * covariance(first_source, force)
                       - covariance(source, force_derivative)
                       + covariance(source, force_square)
                       - 2 * expectation(force) * covariance(source, force))
    assert second == expected_second
    terms = {
        "twice_source_derivative_force_covariance": 2 * covariance(first_source, force),
        "source_force_curvature_covariance": covariance(source, force_derivative),
        "negative_source_force_square_covariance": -covariance(source, force_square),
        "twice_force_mean_source_force_covariance": 2 * expectation(force) * covariance(source, force),
    }
    assert all(value != 0 for value in terms.values())
    local_contact = sum(terms.values())
    assert local_contact == expectation(second_source) - second
    assert local_contact != 0
    omitted_terms_fail = {}
    for name, value in terms.items():
        incomplete_contact = local_contact - value
        assert incomplete_contact != expectation(second_source) - second
        omitted_terms_fail[name] = True

    # This tests the complete coefficient arithmetic, not a new
    # asymptotic theorem or an evaluation of the signed source.
    assert 16 * 180 * 144 == 414720
    assert 3 * Fraction(6 + 4, 2) == 15
    assert 15 * 414720 == 6220800
    assert 2 * 3 * 6220800 == 37324800
    return {
        "schema": "adjoint-conditional-partition-response-v1",
        "check_groups": 2,
        "groups": {
            "actual_partition_and_remote_conditional_derivative": {
                "states": len(states),
                "positive_conditional_weights": True,
                "partition_nonconstant": True,
                "partition_at_zero": str(partition),
                "log_partition_first": str(log_partition_first),
                "log_partition_second": str(log_partition_second),
                "remote_cases": remote_receipts,
                "quotient_series_includes_denominator_derivatives": True,
            },
            "complete_same_block_second_response": {
                "conditional_source_mean": str(mean),
                "first_source_mean_derivative": str(first),
                "second_source_mean_derivative": str(second),
                "conditional_mean_of_second_source_derivative": str(expectation(second_source)),
                "four_contact_terms": as_text(terms),
                "complete_nonzero_local_contact": str(local_contact),
                "each_single_contact_omission_detected": omitted_terms_fail,
                "physical_remote_contact_coefficient_arithmetic": "37324800 = 2 * 3 * 6220800",
            },
        },
        "finite_fixture_is_original_Wilson_lattice": False,
        "original_interacting_integrals_evaluated": 0,
        "analytic_remote_relative_rate": "proved in the analytic note using pinned forest/current inputs",
        "same_block_contact_assigned_remote_rate": False,
        "physical_numerator_signs_proved": False,
        "physical_determinant_margin_proved": False,
        "score_changes": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--output", type=Path)
    output.add_argument("--check", type=Path)
    arguments = parser.parse_args()
    receipt = run()
    if arguments.check:
        assert json.loads(arguments.check.read_text()) == receipt
        print(json.dumps({"check_groups": receipt["check_groups"], "receipt_matches": True,
                          "repository_writes": 0, "original_interacting_integrals_evaluated": 0}, sort_keys=True))
    elif arguments.output:
        arguments.output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        print(json.dumps({"check_groups": receipt["check_groups"], "receipt": arguments.output.name,
                          "original_interacting_integrals_evaluated": 0}, sort_keys=True))
    else:
        print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
