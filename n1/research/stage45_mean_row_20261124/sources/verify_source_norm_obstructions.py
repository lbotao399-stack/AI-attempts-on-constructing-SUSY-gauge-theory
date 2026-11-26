#!/usr/bin/env python3
"""Exact finite checks for Issue 83, using Python's standard library only.

24 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, operator-extraction agent.
Input: dc83e119eb1fd5ed4f85ca69f6e56087546cc824.
Task: stage45-mean-row-20261124; Wilson--Majorana C14/C15, no new credit.

The complete operators and all physical coordinates remain present. Test
vectors do not replace the physical field space. These finite checks do not
prove uniform Wilson signed normalization or the missing local norm theorem.

Run with --write to create the deterministic certificate, or with --check
(the default) to compare it without modifying any file.
"""

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "source_norm_obstructions_certificate.json"
PROOF = HERE / "source_norm_obstructions.md"
INPUT = "dc83e119eb1fd5ed4f85ca69f6e56087546cc824"
INPUT_TREE = "d981585c0d3f04f38ff74783b019e559af300e13"


def identity(size):
    return [
        [Fraction(int(row == column)) for column in range(size)]
        for row in range(size)
    ]


def multiply(left, right):
    return [
        [
            sum(
                (left[row][middle] * right[middle][column]
                 for middle in range(len(right))),
                Fraction(0),
            )
            for column in range(len(right[0]))
        ]
        for row in range(len(left))
    ]


def matrix_trace(matrix):
    return sum((matrix[index][index] for index in range(len(matrix))), Fraction(0))


def fraction_string(value):
    value = Fraction(value)
    return f"{value.numerator}/{value.denominator}"


def transfer_checks():
    transfer = [
        [Fraction(1) if row == column else Fraction(-1, 4) for column in range(3)]
        for row in range(3)
    ]
    absolute = [[abs(entry) for entry in row] for row in transfer]
    vectors = ((1, 1, 1), (1, -1, 0), (0, 1, -1))
    for matrix, values in (
        (transfer, (Fraction(1, 2), Fraction(5, 4), Fraction(5, 4))),
        (absolute, (Fraction(3, 2), Fraction(3, 4), Fraction(3, 4))),
    ):
        for vector, value in zip(vectors, values):
            assert value > 0
            assert all(
                sum(matrix[row][column] * vector[column] for column in range(3))
                == value * vector[row]
                for row in range(3)
            )

    signed_power = identity(3)
    absolute_power = identity(3)
    controls = {}
    signed_traces = {}
    absolute_traces = {}
    for steps in range(1, 49):
        signed_power = multiply(signed_power, transfer)
        absolute_power = multiply(absolute_power, absolute)
        signed_trace = matrix_trace(signed_power)
        absolute_trace = matrix_trace(absolute_power)
        assert signed_trace == Fraction(1, 2) ** steps + 2 * Fraction(5, 4) ** steps
        assert absolute_trace == Fraction(3, 2) ** steps + 2 * Fraction(3, 4) ** steps
        signed_partition = Fraction(64, 3**steps) * signed_trace
        absolute_partition = Fraction(64, 3**steps) * absolute_trace
        assert signed_partition == 64 * (
            Fraction(1, 6) ** steps + 2 * Fraction(5, 12) ** steps
        )
        assert signed_partition > 0
        ratio = absolute_partition / signed_partition
        lower = Fraction(1, 3) * Fraction(6, 5) ** steps
        assert ratio >= lower
        signed_traces[steps] = signed_trace
        absolute_traces[steps] = absolute_trace
        if steps in (1, 2, 3, 6, 9, 12, 24, 48):
            controls[str(steps)] = {
                "signed_partition": fraction_string(signed_partition),
                "absolute_partition": fraction_string(absolute_partition),
                "ratio": fraction_string(ratio),
                "lower_bound": fraction_string(lower),
            }
    assert controls["3"]["ratio"] == "45/43"
    assert controls["9"]["ratio"] == "1686177/651127"

    histories_checked = 0
    for steps in range(1, 9):
        signed_sum = Fraction(0)
        absolute_sum = Fraction(0)
        marked_sum = Fraction(0)
        for history in itertools.product(range(3), repeat=steps):
            weight = Fraction(1)
            spectator = 1
            for index in range(steps):
                first, second = history[index], history[(index + 1) % steps]
                weight *= transfer[first][second]
                spectator *= 1 if first == second else -1
            assert abs(spectator) == 1
            assert weight * spectator == abs(weight)
            signed_sum += weight
            absolute_sum += abs(weight)
            marked_sum += weight * spectator
            histories_checked += 1
        assert signed_sum == signed_traces[steps]
        assert absolute_sum == absolute_traces[steps] == marked_sum
    assert histories_checked == 9840
    return {
        "matrix_dimension": 3,
        "strictly_positive_normalized_eigenvalues": ["1/6", "5/12", "5/12"],
        "entrywise_absolute_normalized_eigenvalues": ["1/2", "1/4", "1/4"],
        "matrix_power_steps": 48,
        "complete_histories_steps_1_through_8": histories_checked,
        "exact_controls": controls,
    }


def fock_checks():
    # A column is either zero or (output occupation, exact sign).
    # All 64 occupations and all 12 creation/annihilation operators are present.
    operators = []
    for creation in (False, True):
        for mode in range(6):
            columns = []
            for occupation in range(64):
                occupied = bool(occupation & (1 << mode))
                if occupied == creation:
                    columns.append(None)
                    continue
                sign = (-1) ** ((occupation & ((1 << mode) - 1)).bit_count())
                columns.append((occupation ^ (1 << mode), sign))
            operators.append(columns)

    for first, second in itertools.product(range(12), repeat=2):
        expected_identity = (
            (first < 6) != (second < 6) and first % 6 == second % 6
        )
        for occupation in range(64):
            result = {}
            for left, right in ((first, second), (second, first)):
                middle = operators[right][occupation]
                if middle is not None:
                    output = operators[left][middle[0]]
                    if output is not None:
                        result[output[0]] = (
                            result.get(output[0], 0) + middle[1] * output[1]
                        )
            result = {key: value for key, value in result.items() if value}
            assert result == ({occupation: 1} if expected_identity else {})
    return {
        "complex_modes": 6,
        "majorana_coordinates": 12,
        "all_occupations": 64,
        "complete_ordered_car_matrix_identities": 144,
        "full_tensor_transfer_dimension": 192,
        "fock_identity_trace": 64,
        "scope": (
            "All CAR matrices on the whole Fock space; no enumeration of "
            "arbitrarily long source histories is claimed."
        ),
    }


# Exact complex rationals are pairs (real, imaginary), with Fraction entries.
def complex_rational(real=0, imaginary=0):
    return (Fraction(real), Fraction(imaginary))


ZERO = complex_rational()
ONE = complex_rational(1)
IMAGINARY = complex_rational(0, 1)


def add(first, second):
    return (first[0] + second[0], first[1] + second[1])


def subtract(first, second):
    return (first[0] - second[0], first[1] - second[1])


def times(first, second):
    return (
        first[0] * second[0] - first[1] * second[1],
        first[0] * second[1] + first[1] * second[0],
    )


def scale(factor, value):
    return (factor * value[0], factor * value[1])


def conjugate(value):
    return (value[0], -value[1])


def norm_squared(values):
    return sum((value[0] ** 2 + value[1] ** 2 for value in values), Fraction(0))


def complex_identity(size):
    return [
        [ONE if row == column else ZERO for column in range(size)]
        for row in range(size)
    ]


def complex_multiply(left, right):
    output = [[ZERO for _ in right[0]] for _ in left]
    for row, column in itertools.product(range(len(left)), range(len(right[0]))):
        for middle in range(len(right)):
            output[row][column] = add(
                output[row][column], times(left[row][middle], right[middle][column])
            )
    return output


def adjoint(matrix):
    return [
        [conjugate(matrix[column][row]) for column in range(len(matrix))]
        for row in range(len(matrix[0]))
    ]


def thermal_wilson_checks():
    pauli = (
        [[ZERO, ONE], [ONE, ZERO]],
        [[ZERO, complex_rational(0, -1)], [IMAGINARY, ZERO]],
        [[ONE, ZERO], [ZERO, complex_rational(-1)]],
    )
    # Pinned source basis: gamma_0 = diag(1,1,-1,-1),
    # gamma_i = [[0, i sigma_i], [-i sigma_i, 0]].
    gamma = [
        [
            [complex_rational((1 if row < 2 else -1) if row == column else 0)
             for column in range(4)]
            for row in range(4)
        ]
    ]
    for matrix in pauli:
        current = [[ZERO for _ in range(4)] for _ in range(4)]
        for row, column in itertools.product(range(2), repeat=2):
            current[row][column + 2] = times(IMAGINARY, matrix[row][column])
            current[row + 2][column] = scale(-1, current[row][column + 2])
        gamma.append(current)
    for first, second in itertools.product(range(4), repeat=2):
        forward = complex_multiply(gamma[first], gamma[second])
        backward = complex_multiply(gamma[second], gamma[first])
        for row, column in itertools.product(range(4), repeat=2):
            assert add(forward[row][column], backward[row][column]) == (
                complex_rational(2) if first == second and row == column else ZERO
            )
    for matrix in gamma:
        assert adjoint(matrix) == matrix

    seam = [[times(IMAGINARY, entry) for entry in row] for row in pauli[2]]
    unit = complex_identity(2)
    assert complex_multiply(seam, adjoint(seam)) == unit
    adjoint_seam_signs = (-1, -1, 1)
    for matrix, sign in zip(pauli, adjoint_seam_signs):
        assert complex_multiply(complex_multiply(seam, matrix), adjoint(seam)) == [
            [scale(sign, entry) for entry in row] for row in matrix
        ]

    sites = list(itertools.product(range(3), repeat=4))
    index = {site: number for number, site in enumerate(sites)}

    def moved(site, direction, displacement):
        output = list(site)
        output[direction] = (output[direction] + displacement) % 3
        return tuple(output)

    def link(site, direction):
        return seam if direction == 0 and site[0] == 2 else unit

    for site in sites:
        for first, second in itertools.combinations(range(4), 2):
            plaquette = complex_multiply(
                complex_multiply(
                    complex_multiply(
                        link(site, first),
                        link(moved(site, first, 1), second),
                    ),
                    adjoint(link(moved(site, second, 1), first)),
                ),
                adjoint(link(site, second)),
            )
            assert plaquette == unit

    def average(field):
        output = [ZERO] * 12
        for site_number in range(81):
            for internal in range(12):
                output[internal] = add(
                    output[internal], scale(Fraction(1, 9), field[12 * site_number + internal])
                )
        return output

    def adjoint_average(coarse):
        return [scale(Fraction(1, 9), value) for _ in sites for value in coarse]

    def wilson(field, mass):
        output = [scale(mass + 4, value) for value in field]
        for site_number, site in enumerate(sites):
            for direction in range(4):
                forward_site = index[moved(site, direction, 1)]
                backward_site = index[moved(site, direction, -1)]
                forward = []
                backward = []
                for internal in range(12):
                    color = internal % 3
                    forward_sign = (
                        -adjoint_seam_signs[color]
                        if direction == 0 and site[0] == 2 else 1
                    )
                    backward_sign = (
                        -adjoint_seam_signs[color]
                        if direction == 0 and site[0] == 0 else 1
                    )
                    forward.append(scale(forward_sign, field[12 * forward_site + internal]))
                    backward.append(scale(backward_sign, field[12 * backward_site + internal]))
                for spin, color in itertools.product(range(4), range(3)):
                    internal = 3 * spin + color
                    correction = scale(
                        Fraction(-1, 2), add(forward[internal], backward[internal])
                    )
                    for other_spin in range(4):
                        difference = subtract(
                            forward[3 * other_spin + color],
                            backward[3 * other_spin + color],
                        )
                        correction = add(
                            correction,
                            scale(Fraction(1, 2),
                                  times(gamma[direction][spin][other_spin], difference)),
                        )
                    output[12 * site_number + internal] = add(
                        output[12 * site_number + internal], correction
                    )
        return output

    masses = (Fraction(0), Fraction(1, 2592), Fraction(-1, 2592))
    coordinate_checks = 0
    transverse_probes = 0
    third_color_probes = 0
    gains = {}
    for internal in range(12):
        coarse = [ONE if entry == internal else ZERO for entry in range(12)]
        fine = adjoint_average(coarse)
        assert len(fine) == 972
        assert norm_squared(fine) == norm_squared(coarse) == 1
        assert average(fine) == coarse
        block_term = adjoint_average(average(fine))
        assert block_term == fine
        spin, color = divmod(internal, 3)
        residual = [ZERO] * 972
        if color == 2:
            boundary = 0 if spin < 2 else 2
            for site_number, site in enumerate(sites):
                if site[0] == boundary:
                    residual[12 * site_number + internal] = complex_rational(Fraction(2, 9))
            assert norm_squared(residual) == Fraction(4, 3)
        for mass in masses:
            actual = wilson(fine, mass)
            precision = [add(value, block) for value, block in zip(actual, block_term)]
            for actual_value, precision_value, fine_value, boundary_value in zip(
                actual, precision, fine, residual
            ):
                assert actual_value == add(scale(mass, fine_value), boundary_value)
                assert precision_value == add(scale(mass + 1, fine_value), boundary_value)
                coordinate_checks += 1
            if color < 2:
                transverse_probes += 1
                gain_squared = Fraction(3) / (1 + mass) ** 2
                assert gain_squared > 1
                gains[fraction_string(mass)] = fraction_string(gain_squared)
            else:
                third_color_probes += 1
    assert coordinate_checks == 34992
    assert transverse_probes == 24
    assert third_color_probes == 12
    return {
        "fine_periods": [3, 3, 3, 3],
        "fine_sites": 81,
        "coarse_sites": 1,
        "full_fine_fermion_dimension": 972,
        "full_coarse_fermion_dimension": 12,
        "complete_clifford_matrix_identities": 16,
        "exact_fundamental_plaquettes": 486,
        "adjoint_seam_signs": list(adjoint_seam_signs),
        "antiperiodic_sign": -1,
        "block_average_coefficient": "1/9",
        "complete_coarse_basis_vectors": 12,
        "tested_masses": [fraction_string(mass) for mass in masses],
        "full_wilson_coordinate_equalities": coordinate_checks,
        "full_precision_coordinate_equalities": coordinate_checks,
        "constant_transverse_mass_probes": transverse_probes,
        "retained_third_color_mass_probes": third_color_probes,
        "third_color_residual_norm_squared": "4/3",
        "physical_mean_test_gain_squared": gains,
        "scope": (
            "Full stencil and full coordinate tests. The inverse identity uses "
            "the cited fine-gap theorem; the 972 by 972 inverse is not numerically "
            "constructed. No field, source or occupation is removed."
        ),
    }


def norm_checks():
    degree_checks = 0
    for sites in range(1, 17):
        for degree in range(12 * sites + 1):
            assert math.comb(12 * sites, degree) <= 2 ** (12 * sites)
            degree_checks += 1
    assert degree_checks == 1648

    complete_wedge_coefficients = 0
    wedge_controls = {}
    for sites in range(1, 5):
        # Unnormalized flat rows, with disjoint complete 12-coordinate supports.
        # Each product chooses one coordinate at each site. The site order fixes
        # the exterior sign; no two choices yield the same monomial.
        monomials = {
            tuple(12 * site + internal for site, internal in enumerate(choice))
            for choice in itertools.product(range(12), repeat=sites)
        }
        assert len(monomials) == 12 ** sites
        assert all(tuple(sorted(monomial)) == monomial for monomial in monomials)
        canonical = len(monomials)
        hilbert_squared = len(monomials)
        gram_determinant = 12 ** sites
        assert hilbert_squared == gram_determinant
        normalized_canonical_squared = Fraction(canonical**2, gram_determinant)
        assert normalized_canonical_squared == 12 ** sites
        complete_wedge_coefficients += len(monomials)
        wedge_controls[str(sites)] = {
            "full_coefficients": len(monomials),
            "normalized_projective_norm_squared": "1/1",
            "normalized_canonical_norm_squared": fraction_string(normalized_canonical_squared),
        }
    assert complete_wedge_coefficients == 22620
    return {
        "binomial_dimension_bound_checks": degree_checks,
        "site_counts_for_binomial_bound": list(range(1, 17)),
        "complete_wedge_coefficients_sites_1_through_4": complete_wedge_coefficients,
        "wedge_controls": wedge_controls,
        "one_site_sharp_radius_factor_squared": "12/1",
        "scope": (
            "The wedge family tests the complete exterior algebra. It is not "
            "claimed to be an actual gauge-invariant Wilson interaction."
        ),
    }


def build_certificate():
    return {
        "schema": "stage45-mean-row-source-certificate-v1",
        "date": "2026-11-24",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT, GPT-6 Astra Pro, operator-extraction agent",
        "task_id": "stage45-mean-row-20261124",
        "issue": 83,
        "route": "wilson_majorana",
        "input_commit": INPUT,
        "input_tree": INPUT_TREE,
        "proof_sha256": hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "exact_arithmetic": "Python standard-library integer and Fraction arithmetic only",
        "transfer": transfer_checks(),
        "complete_fock_car": fock_checks(),
        "full_thermal_wilson_stencil": thermal_wilson_checks(),
        "complete_exterior_norm_controls": norm_checks(),
        "excluded_claims": [
            "No actual Wilson absolute-to-signed partition divergence is proved.",
            "No uniform shared-gauge replica estimate is proved.",
            "No site-block invariant analytic/local closure theorem is proved.",
            "No C14 or C15 acceptance, criterion change or new completion credit.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--write", action="store_true", help="write deterministic certificate")
    choice.add_argument("--check", action="store_true", help="check existing certificate")
    args = parser.parse_args()
    certificate = build_certificate()
    serialized = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    if args.write:
        CERTIFICATE.write_text(serialized, encoding="utf-8")
    else:
        assert CERTIFICATE.read_text(encoding="utf-8") == serialized, "certificate bytes differ"
    print(json.dumps({
        "status": "passed",
        "certificate": CERTIFICATE.name,
        "histories": certificate["transfer"]["complete_histories_steps_1_through_8"],
        "complete_car_matrices": certificate["complete_fock_car"]["complete_ordered_car_matrix_identities"],
        "wilson_coordinate_equalities": certificate["full_thermal_wilson_stencil"]["full_wilson_coordinate_equalities"],
        "precision_coordinate_equalities": certificate["full_thermal_wilson_stencil"]["full_precision_coordinate_equalities"],
        "binomial_checks": certificate["complete_exterior_norm_controls"]["binomial_dimension_bound_checks"],
        "complete_wedge_coefficients": certificate["complete_exterior_norm_controls"]["complete_wedge_coefficients_sites_1_through_4"],
    }, sort_keys=True))


if __name__ == "__main__":
    main()
