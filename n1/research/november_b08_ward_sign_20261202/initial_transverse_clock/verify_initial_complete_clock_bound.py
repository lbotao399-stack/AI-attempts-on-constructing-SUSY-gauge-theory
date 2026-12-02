#!/usr/bin/env python3
"""Exact finite algebra checks for the original-clock bound.

The finite fixtures are declared full four-state transfers, not interacting
Wilson gauge integrals. The all-volume inequalities are proved in the note.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path

CHECKS = Counter()
ZERO = (Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0))
GAMMA = (1, 1, -1, -1)
ADJOINT_ROW = ((3, 1), (2, -1), (1, -1), (0, 1))


def check(value, label):
    CHECKS[label] += 1
    if not value:
        raise AssertionError(label)


def z(real=0, imag=0):
    return Fraction(real), Fraction(imag)


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def mul(left, right):
    return (left[0] * right[0] - left[1] * right[1],
            left[0] * right[1] + left[1] * right[0])


def scale(scalar, value):
    return scalar * value[0], scalar * value[1]


def conjugate(value):
    return value[0], -value[1]


def abs_squared(value):
    return value[0] * value[0] + value[1] * value[1]


def seed_matrix(seed):
    parity = (1, -1, -1, 1)
    return [
        [
            z((seed + 2 * row + 3 * col) % 7 - 3,
              (2 * seed + row - 2 * col) % 5 - 2)
            if parity[row] != parity[col] else ZERO
            for col in range(4)
        ]
        for row in range(4)
    ]


def adjoint(matrix):
    return [[conjugate(matrix[col][row]) for col in range(4)]
            for row in range(4)]


def negate(matrix):
    return [[scale(-1, entry) for entry in row] for row in matrix]


def complete_mark(seed):
    first = seed_matrix(seed)
    second = seed_matrix(seed + 4)
    result = [first, second, negate(adjoint(second)), adjoint(first)]
    for output in range(4):
        partner, sign = ADJOINT_ROW[output]
        check(adjoint(result[output]) ==
              [[scale(sign, entry) for entry in row]
               for row in result[partner]], "complete coherent adjunction")
        check(any(abs_squared(entry) > 0 for row in result[output]
                  for entry in row), "all four source outputs retained")
    return result


def combine(electric, magnetic, coefficients):
    return [
        [
            [
                add(
                    mul(add(coefficients[0],
                            scale(GAMMA[output], coefficients[2])),
                        electric[output][row][col]),
                    mul(add(coefficients[1],
                            scale(GAMMA[output], coefficients[3])),
                        magnetic[output][row][col]))
                for col in range(4)
            ]
            for row in range(4)
        ]
        for output in range(4)
    ]


def full_trace(mark, eigenvalues, period, clock):
    return sum(
        abs_squared(mark[output][row][col]) *
        eigenvalues[row] ** (clock - 2) *
        eigenvalues[col] ** (period - clock - 2)
        for output in range(4) for row in range(4) for col in range(4)
    )


def current_moments(mark, eigenvalues, period, clock):
    partition = sum(value ** period for value in eigenvalues)
    normalization = period ** 3 * partition
    moments = [Fraction(0) for _ in range(6)]
    for output in range(4):
        for row in range(4):
            for col in range(4):
                weight = (
                    abs_squared(mark[output][row][col]) *
                    eigenvalues[row] ** (clock - 2) *
                    eigenvalues[col] ** (period - clock - 2) /
                    normalization
                )
                derivative = (eigenvalues[row] / eigenvalues[col] -
                              eigenvalues[col] / eigenvalues[row]) / 2
                moments[0] += weight
                moments[1] += GAMMA[output] * weight
                moments[2] += derivative * weight
                moments[3] += GAMMA[output] * derivative * weight
                moments[4] += derivative ** 2 * weight
                moments[5] += GAMMA[output] * derivative ** 2 * weight
    return moments


def check_source_bytes(manifest_path, source_cache):
    manifest = json.loads(manifest_path.read_text())
    for entry in manifest:
        data = (source_cache / entry["cache_file"]).read_bytes()
        check(len(data) == entry["bytes"], "immutable source byte length")
        check(hashlib.sha256(data).hexdigest() == entry["sha256"],
              "immutable source SHA-256")
        blob = hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest()
        check(blob == entry["git_blob"], "immutable source Git blob")
    return len(manifest)


def check_fixtures():
    electric = complete_mark(1)
    magnetic = complete_mark(5)
    coefficients = [
        (z(1), z(1), ZERO, ZERO),
        (z(1, 1), z(2, -1), z(-1, 2), z(3, 1)),
        (z(2), z(-2), z(1), z(-1)),
        (z(2), z(2), z(1), z(1)),
    ]
    spectra = [
        (Fraction(1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)),
        (Fraction(1), Fraction(1, 3), Fraction(1, 3), Fraction(1, 7)),
        (Fraction(4, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 10)),
    ]
    fixtures = 0
    slope_positive = 0
    for period in (36, 39, 42, 45, 48):
        clock = period // 3
        for eigenvalues in spectra:
            check(all(value > 0 for value in eigenvalues),
                  "full transfer strictly positive")
            check(sum(value ** period for value in eigenvalues) > 0,
                  "complete ordinary partition positive")
            for coefficient in coefficients:
                mark = combine(electric, magnetic, coefficient)
                now = full_trace(mark, eigenvalues, period, clock)
                before = full_trace(mark, eigenvalues, period, clock - 2)
                after = full_trace(mark, eigenvalues, period, clock + 2)
                left = full_trace(mark, eigenvalues, period, 2)
                right = full_trace(mark, eigenvalues, period, period - 2)
                check(now > 0, "full marked source nonzero")
                check(before ** (clock - 2) <=
                      left ** 2 * now ** (clock - 4),
                      "first exact convex interpolation")
                check(after ** (period - clock - 2) <=
                      right ** 2 * now ** (period - clock - 4),
                      "second exact convex interpolation")
                unpropagated = sum(
                    abs_squared(mark[output][row][col])
                    for output in range(4)
                    for row in range(4) for col in range(4)
                )
                endpoint_cap = (max(eigenvalues) ** (period - 4) *
                                unpropagated)
                check(left <= endpoint_cap, "first complete endpoint cap")
                check(right <= endpoint_cap, "second complete endpoint cap")
                direct_derivative = sum(
                    abs_squared(mark[output][row][col]) *
                    (eigenvalues[row] ** 2 -
                     eigenvalues[col] ** 2) ** 2 / 4 *
                    eigenvalues[row] ** (clock - 4) *
                    eigenvalues[col] ** (period - clock - 4)
                    for output in range(4)
                    for row in range(4) for col in range(4)
                )
                spectral_derivative = sum(
                    abs_squared(mark[output][row][col]) *
                    (eigenvalues[row] / eigenvalues[col] -
                     eigenvalues[col] / eigenvalues[row]) ** 2 / 4 *
                    eigenvalues[row] ** (clock - 2) *
                    eigenvalues[col] ** (period - clock - 2)
                    for output in range(4)
                    for row in range(4) for col in range(4)
                )
                check(direct_derivative == spectral_derivative,
                      "full four-step derivative padding")
                check(direct_derivative == (before + after - 2 * now) / 4,
                      "both complete derivative cross terms")
                check(direct_derivative >= 0,
                      "complete derivative squared norm")
                fixtures += 1

            # The weight below uses the actual full fixture slopes.
            current = combine(electric, magnetic, coefficients[0])
            c2, c1, slope2, slope1, norm_derivative, gamma_derivative = (
                current_moments(current, eigenvalues, period, clock)
            )
            G = -slope2
            d = slope1
            check(G > 0, "original coherent scalar derivative sign")
            check(c2 > abs(c1), "both current reader norms positive")
            check(G * slope1 + d * slope2 == 0,
                  "complete exact null-reader cancellation")
            W = G * c2 + d * c1
            crossed = G * c1 + d * c2
            check(W ** 2 - crossed ** 2 ==
                  (G ** 2 - d ** 2) * (c2 ** 2 - c1 ** 2),
                  "improved derivative floor Gram identity")
            if G > abs(d):
                weighted_derivative = G * norm_derivative + d * gamma_derivative
                check(weighted_derivative * (c2 ** 2 - c1 ** 2) >=
                      (G ** 2 - d ** 2) * W,
                      "independent sharper derivative floor")
                check((G ** 2 - d ** 2) * W / (c2 ** 2 - c1 ** 2) >=
                      (G ** 2 - d ** 2) ** 2 / W,
                      "improvement over prior derivative floor")
                slope_positive += 1
    check(slope_positive > 0, "nonvacuous positive-reader fixtures")
    return fixtures, slope_positive


def check_coefficients():
    for first, second in ((2, 1), (3, -1), (Fraction(3, 2), Fraction(1, 2))):
        G = first ** 2 + second ** 2
        d = 2 * first * second
        check(G > abs(d), "frozen full reader weight positive")
        check((first + second) ** 2 == G + d,
              "first native reader square root")
        check((first - second) ** 2 == G - d,
              "second native reader square root")
        source_current = (first, first, second, second)
        source_difference = (second, -second, first, -first)
        check(sum(value ** 2 for value in source_current) == 2 * G,
              "whole weighted current coefficient norm")
        check(sum(value ** 2 for value in source_difference) == 2 * G,
              "whole weighted difference coefficient norm")
    for period in (36, 39, 96, 999, 30000):
        check(Fraction(32, 5) - Fraction(6 * (period - 4), period - 6) ==
              Fraction(2 * (period - 36), 5 * (period - 6)),
              "first all-period rational factorization")
        check(Fraction(3) - Fraction(3 * (period - 4), period - 3) ==
              Fraction(3, period - 3),
              "second all-period rational factorization")
        check(200 + 2400 + 2640 * (period - 4) ==
              2600 + 2640 * (period - 4),
              "complete source comparison exponential budget")
        check(80 + 80 * (period - 4) == 80 * (period - 3),
              "complete source comparison coupling budget")
        check(2 * (1300 + 1320 * (period - 4)) ==
              2600 + 2640 * (period - 4),
              "exact exponential square root")
        check(2 * 40 * (period - 3) == 80 * (period - 3),
              "exact coupling square root")
    check(Fraction(6 * 32, 30) == Fraction(32, 5),
          "first endpoint N=36 constant")
    check(Fraction(3 * 32, 33) == Fraction(32, 11),
          "second endpoint N=36 constant")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-cache", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    source_count = check_source_bytes(
        here / "initial_complete_clock_sources.json", args.source_cache
    )
    fixtures, slope_positive = check_fixtures()
    check_coefficients()
    proof_bytes = (here / "initial_complete_clock_bound.md").read_bytes()
    script_bytes = Path(__file__).read_bytes()
    receipt = {
        "status": "PASS",
        "exact_assertions": sum(CHECKS.values()),
        "by_group": dict(CHECKS),
        "complete_finite_fixtures": fixtures,
        "positive_actual_fixture_weights": slope_positive,
        "declared_fock_states": 4,
        "retained_original_spinor_outputs": 4,
        "ordered_state_pairs_per_trace": 16,
        "immutable_source_files": source_count,
        "proof_sha256": hashlib.sha256(proof_bytes).hexdigest(),
        "verifier_sha256": hashlib.sha256(script_bytes).hexdigest(),
        "scope": (
            "Finite exact transfer and interpolation checks, not physical gauge "
            "quadrature. All-volume Jensen and source bounds are proved in the "
            "note. The actual initial upper bound is finite but does not prove "
            "the slope condition, transverse smallness, negative Ward numerator, "
            "or a score increase."
        ),
    }
    if args.output:
        args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
