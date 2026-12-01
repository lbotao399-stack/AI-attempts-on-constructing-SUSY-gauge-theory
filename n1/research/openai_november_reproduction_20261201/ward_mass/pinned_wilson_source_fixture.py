#!/usr/bin/env python3
"""Exact finite checks of full Wilson tilt and full clover commutators.

This auxiliary 2^4 rational-link lattice has every site, four spinor
outputs, three adjoint colors, all four clover leaves and the temporal
antiperiodic sign.  It does not evaluate the interacting Haar integral.
No floating-point arithmetic, physical spectral values or reduced
spinor sectors are used.  Run with python -I -B.
"""

from itertools import product
import json

import sympy as sp


I = sp.I
HALF = sp.Rational(1, 2)
ID2 = sp.eye(2)
ID4 = sp.eye(4)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -I], [I, 0]]),
    sp.diag(1, -1),
)
GAMMA = (sp.diag(1, 1, -1, -1),) + tuple(
    sp.BlockMatrix([[sp.zeros(2), I * sigma], [-I * sigma, sp.zeros(2)]]).as_explicit()
    for sigma in PAULI
)
GENERATORS = tuple(-I * sigma / 2 for sigma in PAULI)
SITES = tuple(product(range(2), repeat=4))
SITE_NUMBER = {site: number for number, site in enumerate(SITES)}
SPIN_DIMENSION = 4 * len(SITES)
ADJOINT_DIMENSION = 3 * SPIN_DIMENSION
MASS = sp.Rational(1, 2592)
QUATERNIONS = (
    (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
    (sp.Rational(3, 5), 0, sp.Rational(4, 5), 0),
    (sp.Rational(3, 5), 0, 0, sp.Rational(4, 5)),
    (HALF, HALF, HALF, HALF),
)


def exact(matrix):
    return matrix.applyfunc(sp.expand)


def zero(matrix):
    return all(sp.expand(entry) == 0 for entry in matrix.todok().values())


def equal(left, right):
    assert left.shape == right.shape
    assert zero(sp.SparseMatrix(left - right))


def shifted(site, direction, orientation):
    coordinates = list(site)
    coordinates[direction] = (coordinates[direction] + orientation) % 2
    return tuple(coordinates)


def quaternion_matrix(quaternion):
    return exact(quaternion[0] * ID2 + sum(
        (I * quaternion[i + 1] * PAULI[i] for i in range(3)), sp.zeros(2)
    ))


LINKS = {
    (site, direction): quaternion_matrix(QUATERNIONS[
        (direction + site[0] + 2 * site[1] + 3 * site[2] + 5 * site[3]) % 4
    ])
    for site in SITES for direction in range(4)
}
ADJOINT_LINKS = {
    key: exact(sp.Matrix(3, 3, lambda a, b: -2 * sp.trace(
        GENERATORS[a] * link * GENERATORS[b] * link.H
    ))) for key, link in LINKS.items()
}


def append_block(entries, row_base, column_base, matrix, coefficient=1):
    for row in range(matrix.rows):
        for column in range(matrix.cols):
            value = sp.expand(coefficient * matrix[row, column])
            if value:
                key = (row_base + row, column_base + column)
                entries[key] = entries.get(key, 0) + value


def hop(site, direction, orientation, open_time):
    if open_time and direction == 0 and (
        (orientation == 1 and site[0] == 1)
        or (orientation == -1 and site[0] == 0)
    ):
        return None
    target = shifted(site, direction, orientation)
    if orientation == 1:
        transport = ADJOINT_LINKS[site, direction]
    else:
        transport = ADJOINT_LINKS[target, direction].T
    seam = direction == 0 and (
        (orientation == 1 and site[0] == 1)
        or (orientation == -1 and site[0] == 0)
    )
    return target, transport, -1 if seam else 1


def shift_matrix(direction, open_time=False, seam_only=False):
    entries = {}
    for site in SITES:
        data = hop(site, direction, 1, open_time)
        if data is None:
            continue
        target, transport, spin_sign = data
        if seam_only and not (direction == 0 and site[0] == 1):
            continue
        append_block(entries, 12 * SITE_NUMBER[site], 12 * SITE_NUMBER[target],
                     sp.kronecker_product(ID4, transport), spin_sign)
    return sp.SparseMatrix(ADJOINT_DIMENSION, ADJOINT_DIMENSION, entries)


def wilson(open_time, adjoint=True):
    width = 12 if adjoint else 4
    size = width * len(SITES)
    entries = {(index, index): MASS + 4 for index in range(size)}
    for site in SITES:
        for direction in range(4):
            for orientation in (1, -1):
                data = hop(site, direction, orientation, open_time)
                if data is None:
                    continue
                target, transport, spin_sign = data
                matrix = ID4 - orientation * GAMMA[direction]
                if adjoint:
                    matrix = sp.kronecker_product(matrix, transport)
                append_block(entries, width * SITE_NUMBER[site], width * SITE_NUMBER[target],
                             matrix, -HALF * spin_sign)
    return sp.SparseMatrix(size, size, entries)


def tilt(matrix, q, orientation, adjoint=True):
    width = 12 if adjoint else 4
    return sp.SparseMatrix(matrix.rows, matrix.cols, {
        (row, column): value * q ** (
            orientation * (SITES[row // width][0] - SITES[column // width][0])
        ) for (row, column), value in matrix.todok().items()
    })


def path_product(site, path):
    start = site
    result = ID2
    for direction, orientation in path:
        if orientation == 1:
            result = exact(result * LINKS[site, direction])
            site = shifted(site, direction, 1)
        else:
            site = shifted(site, direction, -1)
            result = exact(result * LINKS[site, direction].H)
    assert site == start
    return result


def curvature(site, first, second):
    paths = (
        ((first, 1), (second, 1), (first, -1), (second, -1)),
        ((second, 1), (first, -1), (second, -1), (first, 1)),
        ((first, -1), (second, -1), (first, 1), (second, 1)),
        ((second, -1), (first, 1), (second, 1), (first, -1)),
    )
    leaves = [path_product(site, path) for path in paths]
    field = exact(sum((leaf - leaf.H for leaf in leaves), sp.zeros(2)) / 8)
    equal(field.H, -field)
    assert sp.trace(field) == 0
    return tuple(sp.expand(-2 * sp.trace(generator * field)) for generator in GENERATORS)


CURVATURE = {
    (site, first, second): curvature(site, first, second)
    for site in SITES for first in range(4) for second in range(first + 1, 4)
}
CLOVER_SPINOR = {
    site: tuple(exact(sum((
        GAMMA[first] * GAMMA[second] * CURVATURE[site, first, second][color]
        for first in range(4) for second in range(first + 1, 4)
    ), sp.zeros(4))) for color in range(3)) for site in SITES
}


def source_matrix(electric=None):
    entries = {}
    for site in SITES:
        for color in range(3):
            matrix = exact(sum((
                GAMMA[first] * GAMMA[second] * CURVATURE[site, first, second][color]
                for first in range(4) for second in range(first + 1, 4)
                if electric is None or ((first == 0) == electric)
            ), sp.zeros(4)))
            for row in range(4):
                for column in range(4):
                    if matrix[row, column]:
                        entries[(4 * SITE_NUMBER[site] + row,
                                 12 * SITE_NUMBER[site] + 3 * column + color)] = matrix[row, column]
    return sp.SparseMatrix(SPIN_DIMENSION, ADJOINT_DIMENSION, entries)


def complete_commutator(q, orientation, open_time):
    curvature_entries = {}
    clifford_entries = {}
    for site in SITES:
        for direction in range(4):
            for hop_orientation in (1, -1):
                data = hop(site, direction, hop_orientation, open_time)
                if data is None:
                    continue
                target, transport, spin_sign = data
                weight = q ** (orientation * (site[0] - target[0])) * spin_sign
                for input_color in range(3):
                    curvature_block = sp.zeros(4)
                    clifford_block = sp.zeros(4)
                    for color in range(3):
                        transported = sum((transport[color, b] * CLOVER_SPINOR[target][b]
                                           for b in range(3)), sp.zeros(4))
                        difference = transported - CLOVER_SPINOR[site][color]
                        curvature_block += (ID4 - hop_orientation * GAMMA[direction]) * difference * transport[color, input_color]
                        clifford_block += hop_orientation * (
                            GAMMA[direction] * CLOVER_SPINOR[site][color]
                            - CLOVER_SPINOR[site][color] * GAMMA[direction]
                        ) * transport[color, input_color]
                    curvature_block = exact(-HALF * weight * curvature_block)
                    clifford_block = exact(HALF * weight * clifford_block)
                    for row in range(4):
                        for column in range(4):
                            key = (4 * SITE_NUMBER[site] + row,
                                   12 * SITE_NUMBER[target] + 3 * column + input_color)
                            curvature_entries[key] = curvature_entries.get(key, 0) + curvature_block[row, column]
                            clifford_entries[key] = clifford_entries.get(key, 0) + clifford_block[row, column]
    return (
        sp.SparseMatrix(SPIN_DIMENSION, ADJOINT_DIMENSION, curvature_entries),
        sp.SparseMatrix(SPIN_DIMENSION, ADJOINT_DIMENSION, clifford_entries),
    )


def main():
    for first in range(4):
        equal(GAMMA[first].H, GAMMA[first])
        for second in range(4):
            equal(GAMMA[first] * GAMMA[second] + GAMMA[second] * GAMMA[first],
                  (2 if first == second else 0) * ID4)
    for key, link in LINKS.items():
        equal(link * link.H, ID2)
        assert sp.expand(link.det()) == 1
        equal(ADJOINT_LINKS[key].T * ADJOINT_LINKS[key], sp.eye(3))
    assert not zero(sp.SparseMatrix(LINKS[SITES[0], 0] * LINKS[SITES[0], 1]
                                   - LINKS[SITES[0], 1] * LINKS[SITES[0], 0]))
    assert all(any(value != 0 for site in SITES for value in CURVATURE[site, first, second])
               for first in range(4) for second in range(first + 1, 4))

    identity = sp.SparseMatrix(sp.eye(ADJOINT_DIMENSION))
    gamma_zero = sp.SparseMatrix(sp.kronecker_product(sp.eye(len(SITES)), GAMMA[0], sp.eye(3)))
    gamma_zero_output = sp.SparseMatrix(sp.kronecker_product(sp.eye(len(SITES)), GAMMA[0]))
    spatial_shifts = [shift_matrix(direction) for direction in range(1, 4)]
    spatial_energy = sum((identity - (shift + shift.H) / 2 for shift in spatial_shifts),
                         sp.SparseMatrix(ADJOINT_DIMENSION, ADJOINT_DIMENSION, {}))
    open_shift = shift_matrix(0, open_time=True)
    open_time_energy = identity - (open_shift + open_shift.H) / 2
    temporal_face = (identity - open_shift.H * open_shift) / 2
    equal(open_time_energy, (open_shift - identity).H * (open_shift - identity) / 2 + temporal_face)
    assert not zero(temporal_face)
    for shift in spatial_shifts:
        equal(identity - (shift + shift.H) / 2, (shift - identity).H * (shift - identity) / 2)

    full_shift = shift_matrix(0)
    full_time_energy = identity - (full_shift + full_shift.H) / 2
    seam = shift_matrix(0, seam_only=True)
    open_wilson = wilson(True)
    full_wilson = wilson(False)
    tilt_checks = 0
    seam_checks = 0
    for q in (1 + MASS / 2, 1 + MASS):
        for orientation in (1, -1):
            sinh = (q - 1 / q) / 2
            cosh = (q + 1 / q) / 2
            spin_exponential = cosh * identity + orientation * sinh * gamma_zero
            tilted_open = tilt(open_wilson, q, orientation)
            rhs = ((1 + MASS - q) * identity + spatial_energy
                   + sinh * (identity - orientation * gamma_zero)
                   + spin_exponential * open_time_energy)
            equal((tilted_open + tilted_open.H) / 2, rhs)
            assert not zero(rhs - spin_exponential * temporal_face
                            - (tilted_open + tilted_open.H) / 2)
            tilt_checks += 1

            q_oriented = q ** orientation
            uniformly_tilted = full_wilson - HALF * (
                (q_oriented ** -1 - 1) * (identity - gamma_zero) * full_shift
                + (q_oriented - 1) * (identity + gamma_zero) * full_shift.H
            )
            seam_correction = -HALF * (
                q_oriented ** -1 * (q_oriented ** 2 - 1) * (identity - gamma_zero) * seam
                + q_oriented * (q_oriented ** -2 - 1) * (identity + gamma_zero) * seam.H
            )
            equal(tilt(full_wilson, q, orientation), uniformly_tilted + seam_correction)
            equal((uniformly_tilted + uniformly_tilted.H) / 2,
                  (1 + MASS - q) * identity + spatial_energy
                  + sinh * (identity - orientation * gamma_zero)
                  + spin_exponential * full_time_energy)
            assert not zero(seam_correction)
            seam_checks += 1

    current = source_matrix()
    electric = source_matrix(electric=True)
    magnetic = source_matrix(electric=False)
    equal(current, electric + magnetic)
    equal(electric - magnetic + gamma_zero_output * current,
          (electric - magnetic) * (identity - gamma_zero))
    equal(electric - magnetic - gamma_zero_output * current,
          (electric - magnetic) * (identity + gamma_zero))
    assert all(any(value != 0 for (row, _), value in current.todok().items() if row % 4 == output)
               for output in range(4))

    commutator_checks = 0
    q = 1 + MASS
    for open_time in (False, True):
        for orientation in (1, -1):
            left = (tilt(wilson(open_time, adjoint=False), q, orientation, adjoint=False) * current
                    - current * tilt(wilson(open_time), q, orientation))
            transport_contact, clifford_contact = complete_commutator(q, orientation, open_time)
            equal(left, transport_contact + clifford_contact)
            assert not zero(transport_contact)
            assert not zero(clifford_contact)
            assert all(any(value != 0 for (row, _), value in left.todok().items() if row % 4 == output)
                       for output in range(4))
            commutator_checks += 1

    # The completing-square coefficient in the written analytic norm proof.
    floor, source_norm, vector_norm = sp.symbols('floor source_norm vector_norm', positive=True)
    assert sp.expand(source_norm * vector_norm - floor * vector_norm ** 2
                     - source_norm ** 2 / (4 * floor)
                     + floor * (vector_norm - source_norm / (2 * floor)) ** 2) == 0
    print(json.dumps({
        "status": "pass",
        "exact_groups": 4,
        "sites": len(SITES),
        "spinor_outputs": 4,
        "adjoint_colors": 3,
        "wilson_matrix_dimension": ADJOINT_DIMENSION,
        "all_six_complete_clovers_nonzero": True,
        "both_orientation_open_tilt_checks": tilt_checks,
        "both_orientation_periodic_seam_checks": seam_checks,
        "complete_curvature_commutator_checks": commutator_checks,
        "omitted_face_seam_curvature_and_clifford_negative_controls": "pass",
        "physical_haar_integral_evaluated": False,
        "actual_current_relative_spin_bound_proved": False,
        "physical_signed_margin_proved": False,
    }, sort_keys=True))


if __name__ == '__main__':
    main()

