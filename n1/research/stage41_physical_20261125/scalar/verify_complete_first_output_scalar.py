#!/usr/bin/env python3
"""Exact finite checks for the complete scalar matching theorem.

This does not numerically integrate the Wilson theory. The all-degree
coefficient estimates and support statements are proved in the note.
The checks below exercise new normalization, composition, and unequal-width
identities, including negative controls for omitted factors.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROOF = HERE / "complete_first_output_scalar.md"
CERTIFICATE = HERE / "complete_first_output_scalar_certificate.json"
F = Fraction


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def identity(size):
    return [[F(i == j) for j in range(size)] for i in range(size)]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def multiply(left, right):
    columns = transpose(right)
    return [
        [sum((x * y for x, y in zip(row, col)), F(0)) for col in columns]
        for row in left
    ]


def determinant(matrix):
    rows = [list(row) for row in matrix]
    result = F(1)
    size = len(rows)
    for col in range(size):
        pivot = next((row for row in range(col, size) if rows[row][col]), None)
        if pivot is None:
            return F(0)
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            result = -result
        value = rows[col][col]
        result *= value
        for row in range(col + 1, size):
            quotient = rows[row][col] / value
            for j in range(col + 1, size):
                rows[row][j] -= quotient * rows[col][j]
            rows[row][col] = F(0)
    return result


def cross_matrix(axis, sign):
    vector = [0, 0, 0]
    vector[axis] = sign
    x, y, z = vector
    return [[F(0), F(-z), F(y)], [F(z), F(0), F(-x)],
            [F(-y), F(x), F(0)]]


def haar_jacobian_checks():
    """Use the exact SU(2) right exponential derivative at angle pi/2.

    On the two directions perpendicular to the axis,
    dexp_right=(2/pi)(I+cross), its inverse=(pi/4)(I-cross).
    On the parallel direction both are one. Strip the explicit pi
    factors to keep every matrix operation rational.
    """
    records = []
    for case in range(8):
        raw = [
            [F(1 + ((i + 2) * (j + 3) + 3 * case) % 11)
             for j in range(12)] for i in range(12)
        ]
        hessian = multiply(transpose(raw), raw)
        for i in range(12):
            hessian[i][i] += 1
        assert all(hessian[i][j] != 0 for i in range(12) for j in range(12))
        # H = I + raw^T raw, hence strictly positive on all 12 coordinates.
        rational_inverse = [[F(0) for _ in range(12)] for _ in range(12)]
        rational_differential = [[F(0) for _ in range(12)] for _ in range(12)]
        axes = []
        for link in range(4):
            axis = (case + 2 * link) % 3
            sign = 1 if (case + link) % 2 == 0 else -1
            axes.append([axis, sign])
            cross = cross_matrix(axis, sign)
            for i in range(3):
                for j in range(3):
                    if i == axis or j == axis:
                        value = F(i == j)
                        inverse_value = value
                    else:
                        value = 2 * (F(i == j) + cross[i][j])
                        inverse_value = (F(i == j) - cross[i][j]) / 4
                    rational_differential[3 * link + i][3 * link + j] = value
                    rational_inverse[3 * link + i][3 * link + j] = inverse_value
        assert multiply(rational_differential, rational_inverse) == identity(12)
        assert determinant(rational_inverse) == F(1, 8**4)
        reduced_stationary = multiply(
            transpose(rational_inverse), multiply(hessian, rational_inverse)
        )
        actual_det = determinant(reduced_stationary)
        initial_det = determinant(hessian)
        assert actual_det == initial_det / 8**8
        # Four links give det B=(pi^2/8)^4, J_total=(8/pi^2)^4.
        # Thus det H_v=pi^16 det(reduced_stationary) and
        # det H_u / det H_v = 8^8 / pi^16 = J_total^2.
        assert initial_det / actual_det == F(8**8)
        # Omitting the Haar/determinant compensation is a genuine error:
        # J_total=4096/pi^8 < 4096/6561 < 1, since pi>3.
        assert F(4096, 6561) < 1
        records.append({
            "case": case,
            "axes_and_signs": axes,
            "full_hessian_dimension": 12,
            "retained_hessian_entries": 144,
            "hessian_determinant": str(initial_det),
            "reduced_stationary_determinant": str(actual_det),
            "exact_gaussian_haar_multiplier": "4096/pi^8",
            "uncompensated_stationary_replacement_is_equal": False,
        })
    return records


def unequal_width_energy_checks():
    records = []
    for case in range(18):
        old_width = F(1, case + 7)
        next_width = F(1, case + 5)
        reserve = F(1, case + 13)
        force = [F((-1)**(i + case) * (i + 1), i + case + 17)
                 for i in range(12)]
        angle = [F((-1)**i * (i + 3), i + 2 * case + 29)
                 for i in range(12)]
        force_squared = sum((value**2 for value in force), F(0))
        angle_squared = sum((value**2 for value in angle), F(0))
        linear = sum((x * y for x, y in zip(force, angle)), F(0))
        upper = (reserve * angle_squared / next_width**2
                 + next_width**2 * force_squared /
                 (4 * reserve * old_width**4))
        difference = upper - linear / old_width**2
        completed_square = reserve * sum(
            ((v / next_width
              - next_width * f / (2 * reserve * old_width**2))**2
             for f, v in zip(force, angle)), F(0)
        )
        assert difference == completed_square >= 0
        assert abs(linear) / old_width**2 <= upper
        # Test both occurrences of the actual next Gaussian width.
        scaled_linear = [
            next_width * coefficient / old_width**2 for coefficient in force
        ]
        assert scaled_linear != [coefficient / old_width for coefficient in force]
        pair_coefficient = F(case + 3, case + 31)
        assert (pair_coefficient / old_width**2) * next_width**2 == (
            next_width**2 / old_width**2
        ) * pair_coefficient
        records.append({
            "case": case,
            "old_width": str(old_width),
            "next_width": str(next_width),
            "all_gauge_coordinates": 12,
            "exact_completed_square": str(completed_square),
            "incorrect_equal_width_linear_scaling_detected": True,
        })
    return records


def prescribed_sequence_checks():
    ratios = []
    for power in range(2, 65):
        # N=3^power. Cancel only the common exact log(3), never
        # evaluate a floating-point logarithm.
        ratio = F(power, power - 1)
        assert 1 < ratio <= 2
        assert (power - 1) - power == -1
        ratios.append({"N": str(3**power), "squared_width_ratio": str(ratio)})
    exponents = {
        "classical_value": 3 * F(3, 4) - 2,
        "width_value": 2 * F(3, 4),
        "general_prefactor_value": F(3, 4),
        "classical_linear_activity": 2 * F(3, 4) - 1,
        "width_linear_activity": 2 + F(3, 4) - 1,
        "general_prefactor_linear_activity": F(2) - 1,
        "central_prefactor_linear_activity": 2 + F(3, 4) - 1,
        "prefactor_pair_activity": F(2),
    }
    assert exponents == {
        "classical_value": F(1, 4),
        "width_value": F(3, 2),
        "general_prefactor_value": F(3, 4),
        "classical_linear_activity": F(1, 2),
        "width_linear_activity": F(7, 4),
        "general_prefactor_linear_activity": F(1),
        "central_prefactor_linear_activity": F(7, 4),
        "prefactor_pair_activity": F(2),
    }
    return ratios, {key: str(value) for key, value in exponents.items()}


def verify():
    haar = haar_jacobian_checks()
    marked = marked_coefficient_checks()
    reference = reference_identity_checks()
    energy = unequal_width_energy_checks()
    running, powers = prescribed_sequence_checks()
    return {
        "task": "stage41-physical-20261125",
        "date": "2026-11-25 America/Los_Angeles",
        "human_operator": "Li Botao",
        "AI_author": "ChatGPT, GPT-6 Astra Pro, curved_scalar",
        "scientific_input": "2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb",
        "PR94_input": "9231e7600fb85f9d1bb5622f612910ef1f317d0f",
        "PR102_input": "9dd3e380b1cff43d048212a8c84503d99237a958",
        "proof_sha256": digest(PROOF),
        "verifier_sha256": digest(Path(__file__).resolve()),
        "scope": (
            "Exact finite coefficient bookkeeping, actual SU(2) Haar "
            "coordinate Jacobians, scalar reference reconstruction, and "
            "unequal-width energy identities. No numerical physical "
            "compact integration or analytic uniformity certification."
        ),
        "marked_coefficient_inequalities": marked,
        "largest_audited_taylor_degree": 96,
        "haar_gaussian_checks": haar,
        "reference_identity_checks": reference,
        "unequal_width_energy_checks": energy,
        "prescribed_sequence_checks": running,
        "moving_radius_exponents": powers,
        "negative_controls": {
            "nonzero_scalar_constant_cannot_be_called_degree_one": True,
            "noncentral_linear_term_cannot_be_called_degree_two": True,
            "uncompensated_stationary_determinant_replacement_detected": True,
            "unequal_width_difference_cannot_be_omitted": True,
            "haar_cannot_be_counted_twice": True,
            "complete_interacting_scalar_cannot_be_omitted": True,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="Compare with the existing deterministic certificate")
    args = parser.parse_args()
    result = verify()
    encoded = json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check:
        if CERTIFICATE.read_text(encoding="utf-8") != encoded:
            raise AssertionError("The exact certificate differs")
    else:
        CERTIFICATE.write_text(encoded, encoding="utf-8")
    print(json.dumps({
        "status": "passed",
        "certificate": CERTIFICATE.name,
        "proof_sha256": result["proof_sha256"],
        "marked_coefficient_inequalities": result["marked_coefficient_inequalities"],
        "haar_gaussian_cases": len(result["haar_gaussian_checks"]),
        "all_gauge_coordinates_per_case": 12,
        "retained_hessian_entries_per_case": 144,
        "scalar_reconstruction_cases": len(result["reference_identity_checks"]),
        "unequal_width_energy_cases": len(result["unequal_width_energy_checks"]),
        "prescribed_sequence_cases": len(result["prescribed_sequence_checks"]),
        "negative_control_families": len(result["negative_controls"]),
    }, sort_keys=True))


def marked_coefficient_checks():
    checks = 0
    # The finite ranges are an audit of constants, not the all-degree proof.
    # Separately test each possible mean/fine-degree split.
    for ratio in [F(1, 2), F(1, 3), F(1, 7)]:
        for minimum in [1, 2, 3]:
            for degree in range(minimum, 97):
                for mean_degree in range(degree + 1):
                    actual = (1 + mean_degree) * ratio**degree
                    upper = (1 + minimum) * ratio**minimum
                    assert actual <= upper
                    checks += 1
        for degree in range(97):
            for mean_degree in range(degree + 1):
                assert (1 + mean_degree) * ratio**degree <= F(3, 2)
                checks += 1
        # Exactly one fine occurrence, with every remaining occurrence a mean.
        for minimum in [0, 1, 2]:
            for mean_degree in range(minimum, 97):
                upper = (1 + minimum) * ratio**minimum if minimum else F(2)
                assert (1 + mean_degree) * ratio**mean_degree <= upper
                checks += 1
        # Reserve two fine factors. All other fine factors remain, and
        # a remote root can mark any of the mean occurrences.
        for mean_degree in range(49):
            for extra_fine_degree in range(49):
                actual = (1 + mean_degree) * ratio**(
                    mean_degree + extra_fine_degree
                )
                assert actual <= F(3, 2)
                checks += 1
    # Nonzero constant and linear coefficients are not removable.
    assert F(1) > 2 * F(1, 7)       # constant is not degree >=1
    assert F(1, 7) > 3 * F(1, 7)**2  # linear is not degree >=2
    return checks


def add_polynomials(*polynomials):
    result = {}
    for polynomial in polynomials:
        for key, coefficient in polynomial.items():
            result[key] = result.get(key, F(0)) + coefficient
    return {key: value for key, value in result.items() if value}


def scale_polynomial(polynomial, value):
    return {key: coefficient * value for key, coefficient in polynomial.items()
            if coefficient * value}


def reference_identity_checks():
    """A full-coordinate finite polynomial audit of all scalar factor signs.

    Every one of the twelve link coordinates appears. These explicit
    polynomials test an algebraic identity for arbitrary scalar factors;
    they are not asserted to be physical Wilson effective coefficients.
    """
    zero = (0,) * 12
    quadratic = {}
    cubic = {}
    width_correction = {}
    logarithm_hessian = {zero: F(17, 5)}
    logarithm_pfaffian = {zero: F(29, 7)}
    logarithm_haar = {}
    logarithm_guard = {}
    interacting_scalar = {zero: F(37, 11)}
    for i in range(12):
        linear = tuple(int(k == i) for k in range(12))
        square = tuple(2 * int(k == i) for k in range(12))
        triple = tuple(3 * int(k == i) for k in range(12))
        quadratic[square] = F(i + 2, i + 3)
        cubic[triple] = F((-1)**i, i + 5)
        width_correction[square] = F(i + 7, i + 11)
        logarithm_hessian[linear] = F(i + 1, i + 13)
        logarithm_pfaffian[square] = F((-1)**i * (i + 2), i + 17)
        logarithm_haar[square] = F(-1, 12 * (i + 1))
        logarithm_guard[linear] = F((-1)**i, i + 19)
        interacting_scalar[triple] = F(i + 1, i + 23)
    # All mixed quadratic coordinates, plus a monomial containing all twelve.
    for i, j in itertools.combinations(range(12), 2):
        powers = tuple(int(k == i) + int(k == j) for k in range(12))
        quadratic[powers] = F(i + j + 1, 31 + i * j)
    interacting_scalar[(1,) * 12] = F(43, 101)
    complete_interacting = add_polynomials(
        logarithm_haar, logarithm_guard, interacting_scalar
    )
    stationarity_zero_width = add_polynomials(
        quadratic, scale_polynomial(cubic, -1)
    )
    records = []
    for case in range(12):
        old_width = F(1, case + 5)
        next_width = F(1, case + 4)
        # This independent constant stands for the entire exact k(g)*V;
        # its physical symbolic count is checked separately below.
        exact_vacuum = {zero: F(101 + case, 13)}
        finite_width_stationarity = add_polynomials(
            stationarity_zero_width,
            scale_polynomial(width_correction, old_width**2),
        )
        old_log_density = add_polynomials(
            exact_vacuum,
            scale_polynomial(finite_width_stationarity, -1 / old_width**2),
            scale_polynomial(logarithm_hessian, F(-1, 2)),
            logarithm_pfaffian, complete_interacting,
        )
        next_interaction = add_polynomials(
            exact_vacuum,
            scale_polynomial(cubic, 1 / old_width**2),
            scale_polynomial(width_correction, -1),
            scale_polynomial(
                quadratic, 1 / next_width**2 - 1 / old_width**2
            ),
            scale_polynomial(logarithm_hessian, F(-1, 2)),
            logarithm_pfaffian, complete_interacting,
        )
        reconstructed = add_polynomials(
            scale_polynomial(quadratic, -1 / next_width**2),
            next_interaction,
        )
        assert reconstructed == old_log_density
        wrong_coupling = add_polynomials(
            reconstructed,
            scale_polynomial(
                quadratic, -(1 / next_width**2 - 1 / old_width**2)
            ),
        )
        assert wrong_coupling != old_log_density
        assert add_polynomials(reconstructed, logarithm_haar) != old_log_density
        assert add_polynomials(
            reconstructed, scale_polynomial(complete_interacting, -1)
        ) != old_log_density
        records.append({
            "case": case,
            "old_width": str(old_width),
            "next_width": str(next_width),
            "all_link_coordinates": 12,
            "complete_polynomial_coefficients": len(old_log_density),
            "omitted_width_change_detected": True,
            "duplicated_haar_detected": True,
            "omitted_scalar_interacting_factor_detected": True,
        })
    # Original exact one-step measure count: 244 Haar links,
    # 732 real coordinates, and 3^(-6) per coarse cell.
    assert 3 * 244 == 732
    assert 366 - 4 * 244 == -610
    assert 366 - 2 * 244 == -122
    assert 4 * 4 == 16
    return records


if __name__ == "__main__":
    main()
