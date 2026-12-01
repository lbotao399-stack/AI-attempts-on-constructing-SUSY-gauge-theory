#!/usr/bin/env python3
"""One exact complete Wilson-operator trace fixture; standard library only.

This builds all 972 original spin/color/site variables on a 3^4 torus.
Every link is an actual rational adjoint SU(2) matrix. Spatial spinors
are periodic and the temporal seam is antiperiodic. No matrix block or
field sector is omitted. The result tests Tr(D_W(m)^dagger D_W(m)) as
an exact polynomial in real m. It does not compute a determinant,
Pfaffian, gauge integral, Ward sign, or continuum limit.

Run: python3 -I -B verify_full_wilson_trace.py
Optional: --source-cache PATH verifies the pinned original Wilson source.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha1, sha256
import itertools
import json
from pathlib import Path
import platform
from time import perf_counter


ZERO = (Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0))
IMAGINARY = (Fraction(0), Fraction(1))
SOURCE = {
    "repository": "lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory",
    "pin": "85526eb1237315a51e674408f064023da3a32b7a",
    "path": "n1/research/stage30_20261124/wilson/ward/current_and_ward.md",
    "git_blob_sha": "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
    "equation": "(2), complete canonical Wilson operator",
}


def add(left, right):
    return (left[0] + right[0], left[1] + right[1])


def scale(value, coefficient):
    return (coefficient * value[0], coefficient * value[1])


def multiply(left, right):
    return (left[0] * right[0] - left[1] * right[1],
            left[0] * right[1] + left[1] * right[0])


def conjugate(value):
    return (value[0], -value[1])


def complex_matrix_product(left, right):
    answer = [[ZERO for _ in right[0]] for _ in left]
    for row in range(len(left)):
        for column in range(len(right[0])):
            for middle in range(len(right)):
                answer[row][column] = add(
                    answer[row][column],
                    multiply(left[row][middle], right[middle][column]))
    return answer


def real_matrix_product(left, right):
    return [[sum(left[row][middle] * right[middle][column]
                 for middle in range(len(right)))
             for column in range(len(right[0]))]
            for row in range(len(left))]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def real_determinant_three(matrix):
    return (matrix[0][0] * (matrix[1][1] * matrix[2][2]
                           - matrix[1][2] * matrix[2][1])
            - matrix[0][1] * (matrix[1][0] * matrix[2][2]
                             - matrix[1][2] * matrix[2][0])
            + matrix[0][2] * (matrix[1][0] * matrix[2][1]
                             - matrix[1][1] * matrix[2][0]))


def rational_quaternion(first, second, third):
    length_squared = first * first + second * second + third * third
    denominator = 1 + length_squared
    return (Fraction(1 - length_squared, denominator),
            Fraction(2 * first, denominator),
            Fraction(2 * second, denominator),
            Fraction(2 * third, denominator))


def adjoint_rotation(quaternion):
    real, first, second, third = quaternion
    assert sum(value * value for value in quaternion) == 1
    return [
        [1 - 2 * second * second - 2 * third * third,
         2 * (first * second - real * third),
         2 * (first * third + real * second)],
        [2 * (first * second + real * third),
         1 - 2 * first * first - 2 * third * third,
         2 * (second * third - real * first)],
        [2 * (first * third - real * second),
         2 * (second * third + real * first),
         1 - 2 * first * first - 2 * second * second],
    ]


def gamma_matrices():
    # Original four-component Euclidean convention, without deleting rows.
    gamma = [[[ZERO for _ in range(4)] for _ in range(4)]
             for _ in range(4)]
    for entry, value in enumerate((1, 1, -1, -1)):
        gamma[0][entry][entry] = scale(ONE, value)
    upper_blocks = [
        [[ZERO, IMAGINARY], [IMAGINARY, ZERO]],
        [[ZERO, ONE], [scale(ONE, -1), ZERO]],
        [[IMAGINARY, ZERO], [ZERO, scale(IMAGINARY, -1)]],
    ]
    for direction, block in enumerate(upper_blocks, start=1):
        for row in range(2):
            for column in range(2):
                gamma[direction][row][column + 2] = block[row][column]
                gamma[direction][row + 2][column] = scale(
                    block[row][column], -1)
    for left_direction in range(4):
        for row in range(4):
            for column in range(4):
                assert gamma[left_direction][row][column] == conjugate(
                    gamma[left_direction][column][row])
        for right_direction in range(4):
            forward = complex_matrix_product(gamma[left_direction],
                                             gamma[right_direction])
            backward = complex_matrix_product(gamma[right_direction],
                                              gamma[left_direction])
            for row in range(4):
                for column in range(4):
                    expected = (scale(ONE, 2)
                                if row == column
                                and left_direction == right_direction
                                else ZERO)
                    assert add(forward[row][column],
                               backward[row][column]) == expected
    return gamma


def main():
    started = perf_counter()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path)
    arguments = parser.parse_args()
    source_checked = False
    if arguments.source_cache is not None:
        raw = (arguments.source_cache / "current_and_ward.md").read_bytes()
        actual_blob = sha1(b"blob " + str(len(raw)).encode("ascii")
                           + b"\0" + raw).hexdigest()
        assert actual_blob == SOURCE["git_blob_sha"]
        source_checked = True

    period = 3
    sites = list(itertools.product(range(period), repeat=4))
    site_index = {site: position for position, site in enumerate(sites)}
    volume = len(sites)
    dimension = 12 * volume
    gamma = gamma_matrices()
    quaternion_pool = [rational_quaternion(*values)
                       for values in ((1, 2, 3), (2, 1, 1),
                                      (1, 3, 1), (2, 3, 1))]
    rotation_pool = [adjoint_rotation(value) for value in quaternion_pool]
    identity_three = [[Fraction(int(row == column))
                       for column in range(3)] for row in range(3)]
    for rotation in rotation_pool:
        assert real_matrix_product(transpose(rotation), rotation) == identity_three
        assert real_determinant_three(rotation) == 1
    assert real_matrix_product(rotation_pool[0], rotation_pool[1]) != (
        real_matrix_product(rotation_pool[1], rotation_pool[0]))

    def following(site, direction):
        result = list(site)
        result[direction] = (result[direction] + 1) % period
        return tuple(result)

    links = {
        (site, direction): rotation_pool[
            (direction + 2 * site[0] + site[1]
             + 2 * site[2] + site[3]) % 4]
        for site in sites for direction in range(4)
    }
    origin = (0, 0, 0, 0)
    plaquette = real_matrix_product(
        real_matrix_product(links[(origin, 0)],
                            links[(following(origin, 0), 1)]),
        real_matrix_product(transpose(links[(following(origin, 1), 0)]),
                            transpose(links[(origin, 1)])))
    assert plaquette != identity_three

    # All entries of D_W(0); structural zeros stay implicit in this full matrix.
    matrix = {}

    def accumulate(row, column, value):
        if value == ZERO:
            return
        key = (row, column)
        value = add(matrix.get(key, ZERO), value)
        if value == ZERO:
            matrix.pop(key, None)
        else:
            matrix[key] = value

    def full_index(site, spinor, color):
        return 12 * site_index[site] + 3 * spinor + color

    for entry in range(dimension):
        accumulate(entry, entry, scale(ONE, 4))
    temporal_seam_bonds = 0
    for site in sites:
        for direction in range(4):
            neighbor = following(site, direction)
            seam_sign = -1 if direction == 0 and site[0] == period - 1 else 1
            temporal_seam_bonds += int(seam_sign == -1)
            rotation = links[(site, direction)]
            for row_spinor in range(4):
                for column_spinor in range(4):
                    identity_entry = ONE if row_spinor == column_spinor else ZERO
                    forward_spin = add(identity_entry,
                                       scale(gamma[direction][row_spinor][column_spinor], -1))
                    backward_spin = add(identity_entry,
                                        gamma[direction][row_spinor][column_spinor])
                    for row_color in range(3):
                        for column_color in range(3):
                            accumulate(
                                full_index(site, row_spinor, row_color),
                                full_index(neighbor, column_spinor, column_color),
                                scale(forward_spin, -Fraction(seam_sign, 2)
                                      * rotation[row_color][column_color]))
                            accumulate(
                                full_index(neighbor, row_spinor, row_color),
                                full_index(site, column_spinor, column_color),
                                scale(backward_spin, -Fraction(seam_sign, 2)
                                      * rotation[column_color][row_color]))
    assert temporal_seam_bonds == period ** 3
    assert {row for row, _ in matrix} == set(range(dimension))
    assert {column for _, column in matrix} == set(range(dimension))

    # Exact coefficient collection of the full Hilbert--Schmidt square.
    coefficient_constant = sum(real * real + imaginary * imaginary
                               for real, imaginary in matrix.values())
    coefficient_linear = sum(2 * matrix.get((entry, entry), ZERO)[0]
                             for entry in range(dimension))
    coefficient_quadratic = Fraction(dimension)
    actual_coefficients = [coefficient_constant, coefficient_linear,
                           coefficient_quadratic]
    expected_coefficients = [Fraction(240 * volume), Fraction(96 * volume),
                             Fraction(12 * volume)]
    assert actual_coefficients == expected_coefficients

    exact_matrix_bytes = "\n".join(
        f"{row},{column}:{value[0]}:{value[1]}"
        for (row, column), value in sorted(matrix.items())).encode("ascii")
    receipt = {
        "passed": True,
        "scope": "One exact complete original Wilson-matrix trace fixture; no Pfaffian, determinant, gauge integral, Ward sign, or continuum result is evaluated.",
        "standalone_command": "python3 -I -B verify_full_wilson_trace.py",
        "executed_command": "python3 -I -B verify_full_wilson_trace.py" + (
            " --source-cache " + str(arguments.source_cache)
            if arguments.source_cache is not None else ""),
        "python_version": platform.python_version(),
        "third_party_dependencies": [],
        "arithmetic": "fractions.Fraction, exact rational real and imaginary parts",
        "periods": [period] * 4,
        "volume": volume,
        "matrix_shape": [dimension, dimension],
        "all_original_variables_retained": True,
        "spinor_components_per_site": 4,
        "adjoint_colors_per_site": 3,
        "stored_nonzero_entries": len(matrix),
        "sparse_implicit_zeros": dimension * dimension - len(matrix),
        "full_sparse_matrix_sha256": sha256(exact_matrix_bytes).hexdigest(),
        "site_dependent_gauge_links": len(links),
        "rational_unit_quaternion_pool": [[str(value) for value in quaternion]
                                         for quaternion in quaternion_pool],
        "each_link_adjoint_orthogonal_with_determinant_one": True,
        "noncommuting_link_pair_checked": True,
        "actual_nonidentity_temporal_spatial_plaquette_checked": True,
        "spatial_spinor_seams": "periodic in all three directions",
        "temporal_spinor_seam": "antiperiodic",
        "temporal_seam_bonds": temporal_seam_bonds,
        "both_orientations_of_each_seam_bond_retained": True,
        "seam_scope": "The prescribed seam is present in the assembled matrix. This trace identity is insensitive to replacing its signs by periodic ones; no negative-control claim is made for detecting the seam from this scalar.",
        "trace_polynomial_in_real_m_ascending_coefficients": [str(value)
                                                             for value in actual_coefficients],
        "expected_trace_polynomial": "12V*m^2 + 96V*m + 240V",
        "source": SOURCE,
        "source_blob_verified_in_this_run": source_checked,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "runtime_seconds": round(perf_counter() - started, 6),
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
