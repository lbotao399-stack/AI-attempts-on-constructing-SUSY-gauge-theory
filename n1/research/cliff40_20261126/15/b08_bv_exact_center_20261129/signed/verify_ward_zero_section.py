#!/usr/bin/env python3
"""Exact algebra checks for the original signed-pair enclosure section.

These are method fixtures, not Wilson gauge configurations or physical
central values. Default execution is read-only and emits a JSON receipt.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
ASSERTIONS = 0


def check(value, message):
    global ASSERTIONS
    ASSERTIONS += 1
    assert value, message


def exact(value):
    return sp.factor(sp.cancel(sp.expand(value)))


def equal(left, right, message):
    if isinstance(left, sp.MatrixBase):
        check(left.shape == right.shape, message + ": shape")
        for a, b in zip(left, right):
            check(exact(a - b) == 0, message)
    else:
        check(exact(left - right) == 0, message)


def psd(matrix, message):
    equal(matrix, matrix.T, message + ": symmetry")
    check(matrix[0, 0] >= 0, message + ": first diagonal")
    check(matrix[1, 1] >= 0, message + ": second diagonal")
    check(exact(matrix.det()) >= 0, message + ": determinant")


def error_matrix(gram, center, output):
    error = output - center
    return (gram - error * error.T).applyfunc(exact)


def completed_square():
    a, b, c, numerator_center, determinant_center, determinant = sp.symbols(
        "a b c numerator_center determinant_center determinant", real=True
    )
    gram = sp.Matrix([[a, b], [b, c]])
    center = sp.Matrix([numerator_center, determinant_center])
    output = sp.Matrix([0, determinant])
    difference = error_matrix(gram, center, output)
    equal(
        difference.det(),
        (a * c - b ** 2) * (1 - numerator_center ** 2 / a)
        - a * (determinant - determinant_center + b * numerator_center / a) ** 2,
        "exact determinant completion on actual P=0 section",
    )
    exclusion = (a * determinant_center - b * numerator_center) ** 2 - (
        (a * c - b ** 2) * (a - numerator_center ** 2)
    )
    equal(
        exclusion,
        a * (a * determinant_center ** 2 - 2 * b * numerator_center
             * determinant_center + c * numerator_center ** 2 - (a * c - b ** 2)),
        "square-root-free origin exclusion with signed off-diagonal",
    )
    equal(
        exclusion,
        -a * error_matrix(gram, center, sp.zeros(2, 1)).det(),
        "origin exclusion equals negative completed determinant",
    )
    return {"exact_symbolic_identities": 3}


def singular_and_boundary_sections():
    gram = sp.Matrix([[1, sp.Rational(3, 5)],
                      [sp.Rational(3, 5), sp.Rational(9, 25)]])
    equal(gram.det(), 0, "rank-one error matrix")
    center_delta = sp.Rational(7, 5)
    for center_p in [-1, -sp.Rational(4, 5), 0, sp.Rational(4, 5), 1]:
        center = sp.Matrix([center_p, center_delta])
        section_delta = center_delta - sp.Rational(3, 5) * center_p
        output = sp.Matrix([0, section_delta])
        psd(error_matrix(gram, center, output), "rank-one section singleton")
        for displacement in [-sp.Rational(1, 101), sp.Rational(1, 101)]:
            displaced = sp.Matrix([0, section_delta + displacement])
            check(error_matrix(gram, center, displaced).det() < 0,
                  "rank-one singleton excludes both displaced outputs")
    outside = sp.Matrix([sp.Rational(5, 4), center_delta])
    check(error_matrix(gram, outside, sp.zeros(2, 1))[0, 0] < 0,
          "rank-one P section is empty outside numerator range")

    gram = sp.Matrix([[0, 0], [0, 4]])
    center = sp.Matrix([0, center_delta])
    for offset in [-2, 0, 2]:
        psd(error_matrix(gram, center, sp.Matrix([0, center_delta + offset])),
            "zero numerator-error diagonal retains full determinant interval")
    check(error_matrix(gram, sp.Matrix([1, center_delta]), sp.Matrix([0, 0]))[0, 0] < 0,
          "zero numerator-error diagonal rejects nonzero numerator center")
    check(error_matrix(gram, center, sp.Matrix([0, center_delta + 3]))[1, 1] < 0,
          "determinant interval endpoint is exact")

    gram = sp.Matrix([[4, 1], [1, 9]])
    for center_p in [-2, 2]:
        center = sp.Matrix([center_p, 3])
        output = sp.Matrix([0, 3 - sp.Rational(center_p, 4)])
        difference = error_matrix(gram, center, output)
        equal(difference, sp.diag(0, sp.Rational(35, 4)),
              "positive-rank boundary P section is a singleton")
        psd(difference, "positive-rank boundary section")

    center = sp.Matrix([0, sp.Rational(2, 7)])
    psd(error_matrix(sp.zeros(2), center, center), "zero error matrix exact center")
    check(error_matrix(sp.zeros(2), center, sp.zeros(2, 1))[1, 1] < 0,
          "zero error matrix preserves nonzero exact determinant")
    return {"covered_cases": ["rank_one", "zero_first_diagonal", "positive_rank_boundary", "zero_matrix"]}


def signed_correlation_section():
    gram = sp.Matrix([[1, sp.Rational(3, 5)], [sp.Rational(3, 5), 1]])
    center = sp.Matrix([sp.Rational(4, 5), -sp.Rational(4, 5)])
    equal(gram.det(), sp.Rational(16, 25), "example error determinant")
    conditional_center = center[1] - gram[0, 1] * center[0] / gram[0, 0]
    radius_squared = gram.det() * (gram[0, 0] - center[0] ** 2) / gram[0, 0] ** 2
    equal(conditional_center, -sp.Rational(32, 25), "signed shifted center")
    equal(radius_squared, sp.Rational(12, 25) ** 2, "conditional radius squared")
    low, high = -sp.Rational(44, 25), -sp.Rational(4, 5)
    for value in [low, high]:
        difference = error_matrix(gram, center, sp.Matrix([0, value]))
        psd(difference, "sharp conditional determinant endpoint")
        equal(difference.det(), 0, "conditional endpoint reaches boundary")
    check(error_matrix(gram, center, sp.zeros(2, 1)).det() < 0,
          "actual P zero and determinant zero cannot coexist in enclosure")
    check(center[1] - 1 < 0 < center[1] + 1,
          "unrestricted determinant interval nevertheless contains zero")

    reversed_gram = sp.Matrix([[1, -sp.Rational(3, 5)], [-sp.Rational(3, 5), 1]])
    reversed_center = center[1] - reversed_gram[0, 1] * center[0]
    equal(reversed_center, -sp.Rational(8, 25), "signed off-diagonal reversal changes section")
    psd(error_matrix(reversed_gram, center, sp.zeros(2, 1)),
        "opposite signed correlation admits common zero")
    equal(reversed_center - sp.Rational(12, 25), -sp.Rational(4, 5),
          "reversed section lower endpoint")
    equal(reversed_center + sp.Rational(12, 25), sp.Rational(4, 25),
          "reversed section upper endpoint")
    return {
        "unrestricted_determinant_interval": ["-9/5", "1/5"],
        "ward_zero_determinant_interval": ["-44/25", "-4/5"],
        "opposite_correlation_zero_interval": ["-4/5", "4/25"],
        "fixture_is_physical": False,
    }


def exact_ratio_interval():
    a, b, c, p, d, ratio = sp.symbols("a b c p d ratio", real=True)
    equal(
        (p - ratio * d) ** 2 - (a - 2 * ratio * b + ratio ** 2 * c),
        (d ** 2 - c) * ratio ** 2 - 2 * (p * d - b) * ratio + p ** 2 - a,
        "complete correlated ratio polynomial",
    )
    gram = sp.Matrix([[1, sp.Rational(3, 5)], [sp.Rational(3, 5), 1]])
    center = sp.Matrix([0, 2])
    roots = [(-3 - 2 * sp.sqrt(21)) / 15, (-3 + 2 * sp.sqrt(21)) / 15]
    for root in roots:
        equal(3 * root ** 2 + sp.Rational(6, 5) * root - 1, 0,
              "displayed exact correlated ratio endpoint")
        functional = sp.Matrix([1, -root])
        center_value = exact((functional.T * center)[0])
        variance = exact((functional.T * gram * functional)[0])
        equal(center_value ** 2, variance, "endpoint support contact")
        output = (center - gram * functional / center_value).applyfunc(exact)
        equal(output[0] - root * output[1], 0, "constructed sharp endpoint has stated ratio")
        difference = error_matrix(gram, center, output)
        psd(difference, "constructed ratio endpoint is in joint enclosure")
        equal(difference.det(), 0, "ratio endpoint reaches error boundary")
        check(output[1] > 0, "original determinant is nonzero at each ratio endpoint")

    rank_one = sp.Matrix([[1, 2], [2, 4]])
    center = sp.Matrix([0, 3])
    for output, root in [(sp.Matrix([-1, 1]), -1), (sp.Matrix([1, 5]), sp.Rational(1, 5))]:
        psd(error_matrix(rank_one, center, output), "rank-one ratio endpoint")
        equal(output[0] / output[1], root, "rank-one ratio endpoint value")
        equal(5 * root ** 2 + 4 * root - 1, 0, "rank-one exact ratio polynomial")
    equal((d ** 2 * ratio ** 2 - 2 * p * d * ratio + p ** 2).subs(ratio, p / d),
          0, "zero error gives exact repeated root")
    return {"full_rank_endpoints": ["(-3-2*sqrt(21))/15", "(-3+2*sqrt(21))/15"],
            "rank_one_endpoints": ["-1", "1/5"]}


def source_provenance():
    registry = json.loads((ROOT / "source_provenance.json").read_text())
    check(registry["base_commit"] == "478dbb65198ba7f5591d2a1bdc145ffc59a0edd2",
          "PR225 base commit")
    check(registry["base_tree"] == "e19673011b58c934154ebd713d8f0a713e9b9059",
          "PR225 base tree")
    for source in registry["inputs"]:
        content = (ROOT / "inputs" / source["filename"]).read_bytes()
        check(len(content) == source["size"], "input byte length")
        check(hashlib.sha256(content).hexdigest() == source["sha256"], "input SHA256")
        blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        check(blob == source["git_blob"], "immutable source Git blob")
    return len(registry["inputs"])


def main():
    groups = []
    for name, operation in [
        ("completed_square_and_exact_origin_exclusion", completed_square),
        ("singular_and_boundary_sections", singular_and_boundary_sections),
        ("signed_correlation_retained_in_zero_section", signed_correlation_section),
        ("exact_correlated_small_ratio_interval", exact_ratio_interval),
    ]:
        before = ASSERTIONS
        result = operation()
        groups.append({"name": name, "passed": True,
                       "internal_assertions": ASSERTIONS - before, "result": result})
    scientific_assertions = ASSERTIONS
    before = ASSERTIONS
    source_count = source_provenance()
    receipt = {
        "author": "ChatGPT, GPT-6 Astra Pro, /root/signed_orientation_38",
        "base_commit": "478dbb65198ba7f5591d2a1bdc145ffc59a0edd2",
        "exact_method_groups": len(groups),
        "scientific_internal_assertions": scientific_assertions,
        "groups": groups,
        "separate_provenance": {"files": source_count, "assertions": ASSERTIONS - before,
                                "included_in_method_group_count": False},
        "physical_integrated_centers_evaluated": 0,
        "actual_mass_brackets_proved": 0,
        "trajectory_valid_tuned_families": 0,
        "completion_credit": 0,
        "scope": "Exact enclosure algebra; fixtures do not evaluate the Wilson integral.",
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
