#!/usr/bin/env python3
"""Exact finite controls for Issue 91's Gaussian and terminal interface.

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro.
Task date: 24 November 2026.
Input: 8316bf4e302d1e3c734f433907e174c983628666.

The cycle kernels are finite controls for complete covariant trace atoms.
They are not the four-dimensional physical Wilson operator. All twelve
internal coordinates are retained. No physical source theorem is inferred
from this finite program. The terminal polynomial theorem is proved in
the companion note using the complete complementary-Pfaffian estimate.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "gaussian_holonomy_certificate.json"
PROOFS = (
    "gaussian_holonomy_factor.md",
    "complete_terminal_energy_bound.md",
)


def identity(size):
    return [[int(i == j) for j in range(size)] for i in range(size)]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def multiply(left, right):
    rows = len(left)
    columns = len(right[0])
    nonzero = [
        [(j, value) for j, value in enumerate(row) if value]
        for row in right
    ]
    answer = [[0] * columns for _ in range(rows)]
    for i in range(rows):
        for k, value in enumerate(left[i]):
            if value:
                for j, other in nonzero[k]:
                    answer[i][j] += value * other
    return answer


def matrix_power(matrix, power):
    if power < 0:
        matrix = transpose(matrix)
        power = -power
    answer = identity(len(matrix))
    while power:
        if power & 1:
            answer = multiply(answer, matrix)
        matrix = multiply(matrix, matrix)
        power //= 2
    return answer


def add(left, right):
    return [[a + b for a, b in zip(x, y)]
            for x, y in zip(left, right)]


def subtract(left, right):
    return [[a - b for a, b in zip(x, y)]
            for x, y in zip(left, right)]


def trace(matrix):
    return sum(matrix[i][i] for i in range(len(matrix)))


def determinant_bareiss(matrix):
    """Exact determinant, with every coordinate kept."""
    work = [row[:] for row in matrix]
    size = len(work)
    previous = 1
    sign = 1
    for pivot_index in range(size - 1):
        pivot_row = next(
            (row for row in range(pivot_index, size)
             if work[row][pivot_index]), None
        )
        if pivot_row is None:
            return 0
        if pivot_row != pivot_index:
            work[pivot_index], work[pivot_row] = (
                work[pivot_row], work[pivot_index]
            )
            sign = -sign
        pivot = work[pivot_index][pivot_index]
        for row in range(pivot_index + 1, size):
            for column in range(pivot_index + 1, size):
                numerator = (
                    work[row][column] * pivot
                    - work[row][pivot_index] * work[pivot_index][column]
                )
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                work[row][column] = quotient
        for row in range(pivot_index + 1, size):
            work[row][pivot_index] = 0
        previous = pivot
    return sign * work[-1][-1]


def block_gauge(rotations):
    size = 12 * len(rotations)
    answer = [[0] * size for _ in range(size)]
    for site, rotation in enumerate(rotations):
        for spin in range(4):
            for color in range(3):
                for other_color in range(3):
                    answer[12 * site + 3 * spin + color][
                        12 * site + 3 * spin + other_color
                    ] = rotation[color][other_color]
    return answer


def full_shift(links):
    """The entire site times spinor times adjoint-color matrix."""
    period = len(links)
    answer = [[0] * (12 * period) for _ in range(12 * period)]
    for site, link in enumerate(links):
        following = (site + 1) % period
        for spin in range(4):
            for color in range(3):
                for other_color in range(3):
                    answer[12 * site + 3 * spin + color][
                        12 * following + 3 * spin + other_color
                    ] += link[color][other_color]
    return answer


def complete_cycle_checks():
    rotations = [
        identity(3),
        [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
        [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
        [[0, 0, 1], [0, 1, 0], [-1, 0, 0]],
    ]
    for rotation in rotations:
        assert multiply(transpose(rotation), rotation) == identity(3)
        assert determinant_bareiss(rotation) == 1
    holonomies = [
        ("identity", identity(3)),
        ("quarter_turn", rotations[1]),
        ("half_turn", [[-1, 0, 0], [0, -1, 0], [0, 0, 1]]),
    ]
    cases = []
    covariance_entries = 0
    positive_gram_entries = 0
    trace_coefficients = 0
    determinants = 0
    first_winding_checks = 0
    for period in (3, 4, 5):
        gauge_rotations = [rotations[site % len(rotations)]
                           for site in range(period)]
        gauge = block_gauge(gauge_rotations)
        whole_identity = identity(12 * period)
        assert multiply(transpose(gauge), gauge) == whole_identity
        for character in (1, -1):
            identity_traces = None
            for name, holonomy in holonomies:
                links = [identity(3) for _ in range(period)]
                links[-1] = [
                    [character * value for value in row] for row in holonomy
                ]
                changed_links = [
                    multiply(multiply(gauge_rotations[site], links[site]),
                             transpose(gauge_rotations[(site + 1) % period]))
                    for site in range(period)
                ]
                shift = full_shift(links)
                changed_shift = full_shift(changed_links)
                assert multiply(transpose(shift), shift) == whole_identity
                expected_shift = multiply(
                    multiply(gauge, shift), transpose(gauge)
                )
                assert changed_shift == expected_shift
                covariance_entries += (12 * period) ** 2
                adjacency = add(shift, transpose(shift))
                changed_adjacency = add(changed_shift, transpose(changed_shift))
                difference = subtract(whole_identity, shift)
                # A=I-(S+S^T)/8. This checks 8(A-3I/4)=(I-S)^T(I-S).
                positive_gram = subtract(
                    [[2 * value for value in row] for row in whole_identity],
                    adjacency
                )
                assert positive_gram == multiply(transpose(difference), difference)
                positive_gram_entries += (12 * period) ** 2
                current = whole_identity
                changed_current = whole_identity
                traces = []
                coefficients = []
                for degree in range(2 * period + 3):
                    actual = trace(current)
                    assert actual == trace(changed_current)
                    expected = 0
                    for forward_count in range(degree + 1):
                        displacement = 2 * forward_count - degree
                        if displacement % period == 0:
                            winding = displacement // period
                            spin_character = (
                                -1 if character == -1 and winding % 2 else 1
                            )
                            expected += (
                                4 * period * comb(degree, forward_count)
                                * spin_character
                                * trace(matrix_power(holonomy, winding))
                            )
                    assert actual == expected
                    if degree < period:
                        nonwinding = (
                            12 * period * comb(degree, degree // 2)
                            if degree % 2 == 0 else 0
                        )
                        assert actual == nonwinding
                    traces.append(actual)
                    if degree:
                        # Complete coefficient of log det(I-B/8).
                        coefficients.append(str(Fraction(-actual, degree * 8 ** degree)))
                        trace_coefficients += 1
                    current = multiply(current, adjacency)
                    changed_current = multiply(changed_current, changed_adjacency)
                if identity_traces is None:
                    identity_traces = traces
                else:
                    assert traces[:period] == identity_traces[:period]
                    exact_first_difference = (
                        8 * period * character * (trace(holonomy) - 3)
                    )
                    assert traces[period] - identity_traces[period] == exact_first_difference
                    assert exact_first_difference != 0
                    first_winding_checks += 1
                integer_precision = subtract(
                    [[8 * value for value in row] for row in whole_identity],
                    adjacency
                )
                changed_integer_precision = subtract(
                    [[8 * value for value in row] for row in whole_identity],
                    changed_adjacency
                )
                exact_det = determinant_bareiss(integer_precision)
                assert exact_det > 0
                assert determinant_bareiss(changed_integer_precision) == exact_det
                determinants += 2
                cases.append({
                    "period": period,
                    "temporal_character": character,
                    "holonomy": name,
                    "complete_coordinate_count": 12 * period,
                    "determinant_of_I_minus_adjacency_over_8":
                        str(Fraction(exact_det, 8 ** (12 * period))),
                    "traces_by_degree": traces,
                    "log_determinant_coefficients_by_positive_degree": coefficients,
                })
    return {
        "scope": (
            "Exact covariant cycle controls, not a physical four-dimensional "
            "Wilson computation. Full 4-spinor times 3-color tensors are retained."
        ),
        "cases": cases,
        "case_count": len(cases),
        "endpoint_covariance_entries": covariance_entries,
        "positive_gap_gram_entries": positive_gram_entries,
        "closed_trace_coefficients": trace_coefficients,
        "full_determinant_evaluations": determinants,
        "first_nonzero_winding_differences": first_winding_checks,
    }


def winding_support_checks():
    periods = (
        (1, 2, 3, 4),
        (2, 2, 2, 2),
        (3, 3, 3, 3),
        (4, 4, 4, 4),
    )
    directions = tuple((axis, sign) for axis in range(4) for sign in (-1, 1))
    words = 0
    closed = 0
    winding = 0
    boundary_cases = 0
    per_period = []
    for sizes in periods:
        this_closed = 0
        this_winding = 0
        for degree in range(6):
            for word in product(directions, repeat=degree):
                location = [0, 0, 0, 0]
                visited = {(0, 0, 0, 0)}
                for axis, sign in word:
                    location[axis] += sign
                    visited.add(tuple(
                        location[coordinate] % sizes[coordinate]
                        for coordinate in range(4)
                    ))
                words += 1
                if all(location[axis] % sizes[axis] == 0 for axis in range(4)):
                    closed += 1
                    this_closed += 1
                    if any(location):
                        assert len(visited) >= min(sizes)
                        winding += 1
                        this_winding += 1
                        boundary_cases += int(len(visited) == min(sizes))
        per_period.append({
            "periods": list(sizes),
            "closed_words_through_length_five": this_closed,
            "nonzero_winding_words_through_length_five": this_winding,
        })
    assert winding and boundary_cases
    return {
        "scope": "Every directed four-dimensional word through length five.",
        "all_words": words,
        "closed_words": closed,
        "nonzero_winding_words": winding,
        "shortest_period_equal_support_cases": boundary_cases,
        "period_cases": per_period,
    }


def lacunary_checks():
    exact_geometric_sums = 0
    for levels in range(65):
        actual = sum((Fraction(1, 3 ** level) for level in range(levels)),
                     Fraction(0))
        expected = Fraction(3, 2) * (1 - Fraction(1, 3 ** levels))
        assert actual == expected
        assert actual <= Fraction(3, 2)
        exact_geometric_sums += 1
    values = sorted({Fraction(numerator, denominator)
                     for numerator in range(1, 7)
                     for denominator in range(1, 5)})
    positive_series_controls = 0
    finite_lacunary_controls = 0
    for value in values:
        upper_sum = Fraction(0)
        for level in range(13):
            argument = value * 3 ** level
            exponential_lower_polynomial = sum(
                (argument ** degree / factorial(degree) for degree in range(7)),
                Fraction(0)
            )
            assert exponential_lower_polynomial >= argument ** 5 / factorial(5)
            rational_upper = Fraction(3 ** (4 * level), 1) / exponential_lower_polynomial
            asserted_upper = Fraction(120, 1) / value ** 5 / 3 ** level
            assert rational_upper <= asserted_upper
            positive_series_controls += 1
            upper_sum += rational_upper
            assert upper_sum <= Fraction(180, 1) / value ** 5
            finite_lacunary_controls += 1
    assert 2 * 81 * 120 * Fraction(3, 2) == 29160
    return {
        "scope": (
            "Exact rational lower polynomials for exp, and exact finite "
            "geometric sums; no floating-point exponential is used."
        ),
        "geometric_sums": exact_geometric_sums,
        "positive_series_controls": positive_series_controls,
        "finite_lacunary_controls": finite_lacunary_controls,
        "distinct_rational_arguments": len(values),
        "factor": 29160,
    }


def terminal_weight_checks():
    measure_weights = ((1, 1, 1), (1, 2, 3), (3, 2, 1), (2, 3, 5))
    cases = 0
    cases_with_negative_scalar = 0
    cases_with_zero_scalar = 0
    for reference_weights in measure_weights:
        reference_mass = sum(reference_weights)
        for event in product((0, 1), repeat=3):
            if not any(event):
                continue
            positive = Fraction(
                sum(weight * flag for weight, flag in zip(reference_weights, event)),
                reference_mass
            )
            for errors in product((Fraction(0), Fraction(1, 1000)), repeat=3):
                error = sum(
                    (weight * value for weight, value in zip(reference_weights, errors)),
                    Fraction(0)
                ) / reference_mass
                scalars = [flag - value for flag, value in zip(event, errors)]
                for multiplier_bound in (1, 2, 3):
                    # multiplier_bound is exactly e^K, so only rationals enter.
                    assert error <= positive / (2 * multiplier_bound ** 2)
                    multiplier_values = sorted({
                        Fraction(1, multiplier_bound),
                        Fraction(1),
                        Fraction(multiplier_bound),
                    })
                    for multipliers in product(multiplier_values, repeat=3):
                        denominator = sum(
                            (weight * factor * scalar
                             for weight, factor, scalar in zip(
                                 reference_weights, multipliers, scalars)),
                            Fraction(0)
                        )
                        positive_mass = sum(
                            (weight * factor for weight, factor in zip(
                                reference_weights, multipliers)),
                            Fraction(0)
                        )
                        assert denominator >= (
                            reference_mass * positive / (2 * multiplier_bound)
                        )
                        assert denominator / positive_mass >= (
                            positive / (2 * multiplier_bound ** 2)
                        )
                        cases += 1
                        cases_with_negative_scalar += int(any(value < 0 for value in scalars))
                        cases_with_zero_scalar += int(any(value == 0 for value in scalars))
    derivative_checks = 0
    for exponent in (Fraction(1, 4), Fraction(1, 2), Fraction(1),
                     Fraction(2), Fraction(3), Fraction(4)):
        for decay in (Fraction(1, 16), Fraction(1, 4), Fraction(1)):
            critical = exponent / decay
            for ratio in (Fraction(1, 4), Fraction(1, 2), Fraction(1),
                          Fraction(2), Fraction(4)):
                point = ratio * critical
                logarithmic_derivative = exponent / point - decay
                assert (logarithmic_derivative > 0) == (ratio < 1)
                assert (logarithmic_derivative == 0) == (ratio == 1)
                assert (logarithmic_derivative < 0) == (ratio > 1)
                derivative_checks += 1
    return {
        "scope": (
            "Finite signed scalar controls for the unnormalized event/error "
            "estimate; not physical partition functions. Zero and negative "
            "scalar values are retained."
        ),
        "bounded_multiplier_cases": cases,
        "cases_with_negative_scalar": cases_with_negative_scalar,
        "cases_with_zero_scalar": cases_with_zero_scalar,
        "energy_moment_critical_point_signs": derivative_checks,
    }


def result():
    return {
        "task": "stage45-energy-rough-20261124",
        "task_date": "2026-11-24",
        "issue": 91,
        "parent_issue": 72,
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro",
        "input_commit": "8316bf4e302d1e3c734f433907e174c983628666",
        "input_tree": "14cf174860b37f6849d2dcc1cd18ddabf35d5ee9",
        "status": "all finite exact checks passed",
        "arithmetic": "Python standard-library integers and Fraction; no floating point",
        "proof_sha256": {
            name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in PROOFS
        },
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "complete_cycle_controls": complete_cycle_checks(),
        "winding_support_controls": winding_support_checks(),
        "lacunary_controls": lacunary_checks(),
        "terminal_weight_controls": terminal_weight_checks(),
        "limits": [
            "Finite controls do not prove cutoff or scale uniformity.",
            "Cycle controls are not an additional physical Wilson calculation.",
            "No source degree is discarded by the analytic theorem; this program "
            "does not claim a new finite physical source certificate.",
            "The generated off-flat scalar and complete radius-H interaction "
            "envelopes remain separate missing estimates.",
            "No C14 or C15 completion or score change is asserted.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="Recompute and compare the frozen certificate bytes.")
    arguments = parser.parse_args()
    certificate = result()
    encoded = (json.dumps(certificate, ensure_ascii=False, sort_keys=True, indent=2)
               + "\n").encode("utf-8")
    if arguments.check:
        assert CERTIFICATE.read_bytes() == encoded, "certificate bytes differ"
        action = "checked"
    else:
        CERTIFICATE.write_bytes(encoded)
        action = "wrote"
    print(json.dumps({
        "action": action,
        "certificate": CERTIFICATE.name,
        "cycle_cases": certificate["complete_cycle_controls"]["case_count"],
        "complete_closed_trace_coefficients":
            certificate["complete_cycle_controls"]["closed_trace_coefficients"],
        "full_determinant_evaluations":
            certificate["complete_cycle_controls"]["full_determinant_evaluations"],
        "four_dimensional_words":
            certificate["winding_support_controls"]["all_words"],
        "nonzero_winding_words":
            certificate["winding_support_controls"]["nonzero_winding_words"],
        "bounded_multiplier_cases":
            certificate["terminal_weight_controls"]["bounded_multiplier_cases"],
        "certificate_sha256": hashlib.sha256(encoded).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()

