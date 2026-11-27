#!/usr/bin/env python3
"""Exact finite fixtures only; not an interacting Wilson-integral evaluator."""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from math import comb, factorial
from pathlib import Path


ROOT = Path(__file__).resolve().parent
INPUT = "30810e06fc34b9fec1fdde22d1fe6f96723cf292"
CHECKS: list[dict[str, object]] = []


def check(name, function):
    details = function()
    CHECKS.append({"name": name, "passed": True, "details": details})


def trim(poly):
    poly = [Fraction(x) for x in poly]
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def add(left, right):
    result = [Fraction(0)] * max(len(left), len(right))
    for index, value in enumerate(left):
        result[index] += value
    for index, value in enumerate(right):
        result[index] += value
    return trim(result)


def scale(poly, number):
    return trim([Fraction(number) * value for value in poly])


def multiply(left, right):
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for first, left_value in enumerate(left):
        for second, right_value in enumerate(right):
            result[first + second] += left_value * right_value
    return trim(result)


def evaluate(poly, point):
    result = Fraction(0)
    for value in reversed(poly):
        result = result * point + value
    return result


def derivative(poly):
    return trim([index * value for index, value in enumerate(poly)][1:] or [0])


def quotient_remainder(numerator, denominator):
    numerator = trim(numerator)
    denominator = trim(denominator)
    assert denominator != [0]
    quotient = [Fraction(0)] * max(1, len(numerator) - len(denominator) + 1)
    while numerator != [0] and len(numerator) >= len(denominator):
        offset = len(numerator) - len(denominator)
        factor = numerator[-1] / denominator[-1]
        quotient[offset] += factor
        numerator = add(numerator, [0] * offset + scale(denominator, -factor))
    return trim(quotient), trim(numerator)


def interpolation(nodes, values):
    result = [Fraction(0)]
    for index, node in enumerate(nodes):
        basis = [Fraction(1)]
        denominator = Fraction(1)
        for other_index, other_node in enumerate(nodes):
            if other_index != index:
                basis = multiply(basis, [-other_node, 1])
                denominator *= node - other_node
        result = add(result, scale(basis, values[index] / denominator))
    return trim(result)


def sturm_sequence(poly):
    sequence = [trim(poly), derivative(poly)]
    while sequence[-1] != [0]:
        _, remainder = quotient_remainder(sequence[-2], sequence[-1])
        if remainder == [0]:
            return sequence
        sequence.append(scale(remainder, -1))
    return sequence[:-1]


def variations(sequence, point):
    values = [evaluate(poly, point) for poly in sequence]
    signs = [1 if value > 0 else -1 for value in values if value]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def source_pins():
    registry = json.loads((ROOT / "source_registry.json").read_text())
    assert registry["scientific_input"] == INPUT
    assert len(registry["sources"]) == 4
    for entry in registry["sources"]:
        data = (ROOT / entry["file"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert entry["commit"] == INPUT
        assert entry["bytes"] == len(data)
        assert entry["sha256"] == hashlib.sha256(data).hexdigest()
        assert entry["git_blob"] == blob == entry["fresh_response_git_blob"]
        assert entry["fresh_network_fetch_in_this_packet"] is True
        assert entry["original_provenance"]["commit"] != INPUT
    return {"verified_source_files": 4, "input": INPUT}


def physical_degrees():
    rows = []
    for period in (36, 39, 48, 60):
        degree = 12 * period**4 - 2 * period // 3 - 1
        assert period % 3 == 0 and degree % 2 == 1
        assert degree + 1 == 12 * period**4 - 2 * period // 3
        rows.append({"N": period, "degree": degree, "grid_nodes": degree + 1})
    assert rows[0]["grid_nodes"] == 20155368
    return rows


def finite_differences(degree):
    left, right = Fraction(-7, 12), Fraction(5, 9)
    spacing = (right - left) / degree
    nodes = [left + index * spacing for index in range(degree + 1)]
    for power in range(degree + 1):
        value = sum(
            (-1) ** (degree - index) * comb(degree, index) * node**power
            for index, node in enumerate(nodes)
        )
        assert value == (factorial(degree) * spacing**degree if power == degree else 0)
    return {"degree": degree, "all_powers_checked": list(range(degree + 1))}


def complete_interpolation():
    for degree in (1, 2, 3, 5, 7):
        coefficients = [Fraction((-1)**index * (index + 2), 2 * index + 1)
                        for index in range(degree + 1)]
        nodes = [Fraction(index**2 + index - 4, 9) for index in range(degree + 1)]
        values = [evaluate(coefficients, node) for node in nodes]
        assert interpolation(nodes, values) == trim(coefficients)
    return {"degrees": [1, 2, 3, 5, 7], "reconstruction": "every coefficient exactly"}


def varying_normalization_weights():
    for degree in range(1, 8):
        nodes = [Fraction(index, degree) for index in range(degree + 1)]
        partitions = [Fraction(index + 2, 3) for index in range(degree + 1)]
        values = [(-1)**(degree - index) * partitions[index]**2
                  for index in range(degree + 1)]
        polynomial = interpolation(nodes, values)
        weighted_sum = sum(comb(degree, index) * partitions[index]**2
                           for index in range(degree + 1))
        exact_bound = polynomial[-1] * factorial(degree) * Fraction(1, degree)**degree / weighted_sum
        normalized_maximum = max(abs(value) / partition**2
                                 for value, partition in zip(values, partitions))
        assert exact_bound == normalized_maximum == 1
        crude_bound = polynomial[-1] * factorial(degree) * Fraction(1, 2 * degree)**degree / max(partitions)**2
        assert 0 < crude_bound <= exact_bound
    return {"degrees": list(range(1, 8)), "weights": "positive, unequal; weighted bound saturated",
            "scope": "algebraic partition-weight fixtures, not Wilson evaluations"}


def disconnected_quantile_spacing():
    intervals = [(Fraction(-7, 3), Fraction(-5, 3)),
                 (Fraction(-2, 3), Fraction(-1, 6)),
                 (Fraction(3, 4), Fraction(5, 4))]
    length = sum(right - left for left, right in intervals)
    assert length == Fraction(5, 3)

    def quantile(target):
        if target == length:
            return intervals[-1][1]
        cumulative = Fraction(0)
        for left, right in intervals:
            if target <= cumulative + right - left:
                return left + target - cumulative
            cumulative += right - left
        raise AssertionError("unreached quantile")

    for degree in range(1, 9):
        nodes = [quantile(Fraction(index, degree) * length) for index in range(degree + 1)]
        reciprocal_sum = Fraction(0)
        for index, node in enumerate(nodes):
            denominator = Fraction(1)
            for other_index, other_node in enumerate(nodes):
                if other_index < index:
                    assert node - other_node >= Fraction(index - other_index, degree) * length
                if index != other_index:
                    denominator *= node - other_node
            bound = (degree / length)**degree / (factorial(index) * factorial(degree - index))
            assert abs(1 / denominator) <= bound
            reciprocal_sum += abs(1 / denominator)
        assert reciprocal_sum <= (2 * degree / length)**degree / factorial(degree)
        coefficients = [Fraction((-1)**index * (index + 1), index + 2)
                        for index in range(degree + 1)]
        values = [evaluate(coefficients, node) for node in nodes]
        assert interpolation(nodes, values)[-1] == coefficients[-1]
        assert abs(coefficients[-1]) <= max(abs(value) for value in values) * reciprocal_sum
    return {"degrees": list(range(1, 9)), "set_components": 3,
            "exact_set_length": str(length), "checked": "all pairwise spacings and reciprocal products"}


def sharp_degree_two_sublevel_fixture():
    polynomial = [Fraction(-1), Fraction(0), Fraction(2)]
    nodes = [Fraction(-1), Fraction(0), Fraction(1)]
    values = [evaluate(polynomial, node) for node in nodes]
    assert values == [1, -1, 1]
    assert interpolation(nodes, values) == polynomial
    assert Fraction(2)**2 * polynomial[-1] * factorial(2) == Fraction(4)**2
    assert evaluate(derivative(polynomial), 0) == 0
    return {"polynomial": "2*m^2-1", "interval": "[-1,1]", "threshold": 1,
            "length_inequality": "equality at degree two"}


def superlevel_component_counts():
    previous, current = [Fraction(1)], [Fraction(0), Fraction(1)]
    rows = []
    for degree in range(1, 7):
        if degree > 1:
            previous, current = current, add(multiply([0, 2], current), scale(previous, -1))
        square_minus_threshold = add(multiply(current, current), [Fraction(-1, 4)])
        sequence = sturm_sequence(square_minus_threshold)
        assert len(sequence[-1]) == 1 and sequence[-1] != [0]
        count = variations(sequence, Fraction(-1)) - variations(sequence, Fraction(1))
        assert count == 2 * degree
        assert evaluate(square_minus_threshold, -1) == Fraction(3, 4)
        assert evaluate(square_minus_threshold, 1) == Fraction(3, 4)
        rows.append({"degree": degree, "simple_real_crossings": count,
                     "positive_length_components": degree + 1})
    return {"method": "exact rational Sturm sequences", "fixtures": rows}


def isolated_superlevel_components():
    polynomial = [0, -3, 0, 1]
    square_minus_threshold = add(multiply(polynomial, polynomial), [-4])
    factorization = multiply([-4, 0, 1], multiply([-1, 0, 1], [-1, 0, 1]))
    assert square_minus_threshold == factorization
    for point in (-2, -1, 1, 2):
        assert evaluate(square_minus_threshold, point) == 0
    for point in (Fraction(-3, 2), Fraction(0), Fraction(3, 2)):
        assert evaluate(square_minus_threshold, point) < 0
    for point in (Fraction(-3), Fraction(3)):
        assert evaluate(square_minus_threshold, point) > 0
    return {"polynomial": "m^3-3*m", "threshold": 2,
            "root_multiplicities": [1, 2, 2, 1],
            "components": "two exterior intervals and two isolated points"}


def root_distance_relative_bound():
    polynomial = multiply([2, 1], multiply([Fraction(1, 9), Fraction(-2, 3), 1],
                                         [Fraction(25, 36), -1, 1]))
    assert len(polynomial) - 1 == 5
    real_parts = [Fraction(-2), Fraction(1, 3), Fraction(1, 3), Fraction(1, 2), Fraction(1, 2)]
    for mass in (Fraction(-3), Fraction(3, 2), Fraction(3)):
        distance = min(abs(mass - root_real_part) for root_real_part in real_parts)
        response = abs(evaluate(derivative(polynomial), mass) / evaluate(polynomial, mass))
        assert distance > 0 and response <= Fraction(5) / distance
    return {"degree": 5, "roots": "-2, 1/3 (twice), 1/2+2i/3, 1/2-2i/3",
            "checked_masses": ["-3", "3/2", "3"]}


def improvement_factor():
    length, anchor, partition_square = Fraction(7, 9), Fraction(5, 11), Fraction(13, 7)
    for degree in range(1, 17):
        old = anchor / partition_square * (length / (4 * (degree + 1)))**degree
        new = anchor / partition_square * factorial(degree) * (length / (4 * degree))**degree
        ratio = factorial(degree) * Fraction(degree + 1, degree)**degree
        assert new / old == ratio and ratio > 1
    return {"degrees": list(range(1, 17)), "identity": "new/old = degree! * ((degree+1)/degree)^degree"}


def simultaneous_measure_and_width():
    length = Fraction(7, 13)
    for degree in range(1, 17):
        excluded_radius = length / (8 * degree)
        assert length / 2 - 2 * degree * excluded_radius == length / 4
        assert (degree + 1) + degree == 2 * degree + 1
        width = length / (4 * (2 * degree + 1))
        assert width * (2 * degree + 1) == length / 4
        assert degree / excluded_radius == 8 * degree**2 / length
    return {"degrees": list(range(1, 17)), "retained_fraction": "1/4"}


def non_tuning_counterexample():
    for degree in (1, 3, 5, 9):
        denominator = [Fraction(0)] * degree + [Fraction(1)]
        numerator = denominator[:]
        quotient, remainder = quotient_remainder(numerator, denominator)
        assert quotient == [1] and remainder == [0]
        for mass in (Fraction(-1, 2592), Fraction(1, 5184), Fraction(1, 2592)):
            assert evaluate(numerator, mass) / evaluate(denominator, mass) == 1
        assert evaluate(numerator, 0) == evaluate(denominator, 0) == 0
    return {"degrees": [1, 3, 5, 9], "quotient": "exactly one wherever the denominator is nonzero",
            "scope": "algebraic inference counterexample only, not a Wilson measure"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    arguments = parser.parse_args()
    check("four_fresh_input_source_pins", source_pins)
    check("physical_degree_and_fixed_grid_cardinality", physical_degrees)
    for degree in range(1, 9):
        check(f"finite_difference_all_powers_degree_{degree}", lambda degree=degree: finite_differences(degree))
    check("complete_polynomial_interpolation", complete_interpolation)
    check("varying_normalization_weights_saturate_bound", varying_normalization_weights)
    check("disconnected_quantile_spacing_and_products", disconnected_quantile_spacing)
    check("degree_two_sublevel_constant_equality", sharp_degree_two_sublevel_fixture)
    check("maximum_superlevel_components_exact_sturm", superlevel_component_counts)
    check("isolated_superlevel_components_multiplicity", isolated_superlevel_components)
    check("complex_roots_and_relative_response", root_distance_relative_bound)
    check("factorial_improvement_exact_ratio", improvement_factor)
    check("simultaneous_measure_width_response_constants", simultaneous_measure_and_width)
    check("calibration_does_not_imply_ward_tuning", non_tuning_counterexample)
    hashes = {}
    for name in ("constructive_original_mass_calibration.md", Path(__file__).name, "source_registry.json"):
        hashes[name] = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
    certificate = {
        "scientific_input": INPUT,
        "author": "ChatGPT, GPT-6 Astra Pro, /root/conditioning_research",
        "human_operator": "Li Botao",
        "declared_checks": len(CHECKS),
        "passed_checks": sum(item["passed"] for item in CHECKS),
        "arithmetic": "Python standard-library integer and Fraction arithmetic only",
        "tests": CHECKS,
        "sha256": hashes,
        "scope": "Finite algebra and provenance fixtures. No evaluation of an interacting Wilson integral, no arbitrary-volume theorem certification, no critical-root or score conclusion.",
        "independent_review": False,
        "lean_verification": False,
    }
    if arguments.write_certificate:
        (ROOT / "constructive_original_mass_calibration_certificate.json").write_text(
            json.dumps(certificate, indent=2) + "\n"
        )
    print(json.dumps({"declared_checks": len(CHECKS), "passed_checks": certificate["passed_checks"],
                      "certificate_written": arguments.write_certificate, "scientific_input": INPUT}, indent=2))


if __name__ == "__main__":
    main()
