#!/usr/bin/env python3
"""Exact full-field fixtures and constants; analytic heat theorem is separate."""
import hashlib
import itertools
import json
import platform
from fractions import Fraction
from pathlib import Path

import sympy as s


def main():
    checks = []

    def check(name, condition, detail=None):
        if not bool(condition):
            raise AssertionError(name)
        checks.append({"name": name, "passed": True, "detail": detail})

    # All original color and site coordinates; the kinetic spin action is I_4.
    rotations = [s.eye(3),
                 s.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                 s.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
                 s.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
    check("whole_proper_orthogonal_color_transports",
          all(a.T * a == s.eye(3) and a.det() == 1 for a in rotations))
    sites = list(itertools.product(range(2), repeat=4))
    number = {x: i for i, x in enumerate(sites)}
    shifts = []
    for mu in range(4):
        matrix = s.zeros(48)
        for x in sites:
            y = list(x)
            y[mu] = (y[mu] + 1) % 2
            left, right = number[x], number[tuple(y)]
            rotation = rotations[(mu + sum((i + 1) * a for i, a in enumerate(x))) % 4]
            seam = -1 if mu == 0 and x[0] == 1 else 1
            matrix[3 * left:3 * left + 3, 3 * right:3 * right + 3] = seam * rotation
        check(f"full_original_covariant_shift_{mu}", matrix.T * matrix == s.eye(48))
        shifts.append(matrix)
    temporal = s.eye(48) - (shifts[0] + shifts[0].T) / 2
    spatial = 3 * s.eye(48) - sum((a + a.T for a in shifts[1:]), s.zeros(48)) / 2
    full = temporal + spatial
    check("noncommuting_complete_temporal_spatial_terms",
          temporal * spatial != spatial * temporal)
    check("complete_positive_covariant_forms",
          temporal == (shifts[0] - s.eye(48)).T * (shifts[0] - s.eye(48)) / 2
          and spatial == sum(((a - s.eye(48)).T * (a - s.eye(48)) / 2
                              for a in shifts[1:]), s.zeros(48)))
    check("all_192_coordinates_in_full_spinor_trace",
          4 * s.trace(s.eye(48)) == 192 and 4 * s.trace(full) == 768)

    temporal_powers, spatial_powers = [s.eye(48)], [s.eye(48)]
    for _ in range(4):
        temporal_powers.append(temporal_powers[-1] * temporal)
        spatial_powers.append(spatial_powers[-1] * spatial)
    trace_records = []
    for left_power in range(5):
        for right_power in range(5):
            a, b = temporal_powers[left_power], spatial_powers[right_power]
            whole = 4 * s.trace(a * b)
            diagonal = 4 * sum(s.trace(a[3 * i:3 * i + 3, 3 * i:3 * i + 3]
                                        * b[3 * i:3 * i + 3, 3 * i:3 * i + 3])
                               for i in range(16))
            trace_records.append({"temporal_power": left_power,
                                  "spatial_power": right_power,
                                  "whole_spinor_trace": str(whole),
                                  "diagonal_block_trace": str(diagonal)})
    check("all_25_full_trace_product_diagonal_identities",
          all(a["whole_spinor_trace"] == a["diagonal_block_trace"] for a in trace_records))

    # A separate exact full-matrix inertia check at the proved small threshold.
    threshold = Fraction(1, 36864 * 2 ** 2)
    rational_matrix = [[Fraction(full[i, j]) - (threshold if i == j else 0)
                        for j in range(48)] for i in range(48)]
    pivots = []
    for index in range(48):
        pivot = rational_matrix[index][index]
        if pivot == 0:
            raise AssertionError("zero pivot in declared exact fixture")
        pivots.append(pivot)
        for row in range(index + 1, 48):
            for column in range(row, 48):
                value = rational_matrix[row][column] - (
                    rational_matrix[row][index] * rational_matrix[index][column] / pivot)
                rational_matrix[row][column] = value
                rational_matrix[column][row] = value
    check("full_noncommuting_fixture_inertia_at_threshold",
          4 * sum(pivot < 0 for pivot in pivots) <= 8,
          {"full_spinor_dimension": 192,
           "eigenvalues_below_threshold": 4 * sum(pivot < 0 for pivot in pivots),
           "threshold": str(threshold)})

    flat_records = []
    for period in (2, 3):
        if period == 2:
            periodic_cosines = [s.Integer(1), -s.Integer(1)]
            thermal_cosines = [s.Integer(0), s.Integer(0)]
            heat_log_multiplier = 1
        else:
            periodic_cosines = [s.Integer(1), -s.Rational(1, 2), -s.Rational(1, 2)]
            thermal_cosines = [s.Rational(1, 2), -s.Integer(1), s.Rational(1, 2)]
            heat_log_multiplier = 2
        eigenvalues = []
        for color in range(3):
            time = periodic_cosines if color < 2 else thermal_cosines
            for momentum in itertools.product(range(period), repeat=4):
                value = 1 - time[momentum[0]] + sum(1 - periodic_cosines[momentum[mu]]
                                                    for mu in range(1, 4))
                eigenvalues.extend([value] * 4)
        periodic_trace = sum(s.Rational(2) ** (-heat_log_multiplier * (1 - a))
                             for a in periodic_cosines)
        thermal_trace = sum(s.Rational(2) ** (-heat_log_multiplier * (1 - a))
                            for a in thermal_cosines)
        actual = sum(s.Rational(2) ** (-heat_log_multiplier * a) for a in eigenvalues)
        sharp = 4 * periodic_trace ** 3 * (2 * periodic_trace + thermal_trace)
        old = 12 * periodic_trace ** 4
        check(f"entire_flat_thermal_spectrum_{period}",
              len(eigenvalues) == 12 * period ** 4 and eigenvalues.count(0) == 8)
        check(f"sharp_full_thermal_heat_equality_{period}", actual == sharp and sharp < old)
        check(f"all_flat_eigenvalues_above_eight_low_positions_{period}",
              sorted(eigenvalues)[8] > s.Rational(1, 36864 * period ** 2)
              and sum(abs(value - s.Rational(1, 36864 * period ** 2))
                      - (value - s.Rational(1, 36864 * period ** 2)) for value in eigenvalues)
              == 16 * s.Rational(1, 36864 * period ** 2))
        flat_records.append({"period": period, "full_dimension": len(eigenvalues),
                             "heat_parameter": f"{heat_log_multiplier} log(2)",
                             "exact_trace": str(actual),
                             "old_periodic_bound": str(old),
                             "improvement": str(old - sharp)})
    check("rational_sharp_trace_values",
          flat_records[0]["exact_trace"] == "875/32"
          and flat_records[1]["exact_trace"] == "7125/256")

    check("periodic_gaussian_constant",
          s.Rational(22, 7) < s.Rational(8192, 2500))
    j = s.symbols("j", integer=True, nonnegative=True)
    check("whole_odd_gaussian_exponent_identity",
          s.expand(8 * (j + s.Rational(1, 2)) ** 2 - (2 + 16 * j)
                   - 8 * j * (j - 1)) == 0)
    check("paired_geometric_bound_indices",
          all(k * (k + 1) >= 2 * k for k in range(65)))
    rational_thermal = s.Rational(2 * 16385, 2049 * 16384)
    check("exact_thermal_exponential_rational_upper_bound",
          rational_thermal == s.Rational(16385, 16785408)
          and rational_thermal < s.Rational(1, 1000))
    rational_full = 4 * s.Rational(51, 50) ** 3 * (s.Rational(102, 50) + s.Rational(1, 1000))
    check("exact_full_heat_threshold",
          rational_full == s.Rational(270740691, 31250000)
          and rational_full < s.Rational(35, 4))
    check("exact_ninth_eigenvalue_and_zero_count_constants",
          1024 * 36 == 36864
          and s.Rational(35, 4) * s.Rational(36, 35) == 9
          and s.Rational(1, 36864) * 1024 == s.Rational(1, 36)
          and 54 ** 2 < 3072 < 57 ** 2)
    x = s.symbols("x", positive=True)
    check("strict_logarithmic_lower_bound_derivative",
          s.simplify(s.diff(s.log(1 + x) - x / (1 + x), x) - x / (1 + x) ** 2) == 0)
    check("geometric_exponential_upper_bound_derivative",
          s.simplify(s.diff(-s.log(1 - x) - x, x) - x / (1 - x)) == 0)

    here = Path(__file__).resolve().parent
    proof = here / "thermal_holonomy_heat_bound.md"
    certificate = {
        "schema_version": 1, "status": "passed", "declared_exact_checks": len(checks),
        "python": platform.python_version(), "sympy": s.__version__, "checks": checks,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "full_trace_product_records": trace_records, "complete_flat_fixtures": flat_records,
        "finite_scope": "Complete noncommuting 2^4 covariant kinetic matrices, all spin multiplicities, exact rational inertia and diagonal trace product, sharp full 2^4/3^4 thermal spectra, exact rational constants.",
        "analytic_boundary": "Finite fixtures do not prove the arbitrary-gauge heat theorem, original normalization, actual tuning, physical mass gap or a new milestone.",
    }
    print(json.dumps(certificate, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
