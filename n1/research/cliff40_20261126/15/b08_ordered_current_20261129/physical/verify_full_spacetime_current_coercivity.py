#!/usr/bin/env python3
"""Exact full-spinor algebra for the original current-kernel proof.

This verifies algebraic coefficients and immutable inputs. It executes no
interacting lattice integral and supplies no separated-time sign estimate.
The zero-mass extension is the polynomial-minor argument in the proof.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
GROUPS = {}


def scalar_zero(expression):
    expanded = sp.expand(expression)
    if expanded != 0:
        expanded = sp.cancel(expanded)
    assert expanded == 0, str(expanded)


def matrix_zero(matrix):
    for entry in matrix:
        scalar_zero(entry)


def full_clifford_matrices():
    # The unchanged complete frame in the pinned original verifier.
    zero2 = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero2.row_join(sp.I * p).col_join((-sp.I * p).row_join(zero2))
        for p in sigma
    ]
    return gamma, charge


def full_directional_hopping(gamma):
    identity = sp.eye(4)
    for mu in range(4):
        matrix_zero(gamma[mu].H - gamma[mu])
        matrix_zero(gamma[mu] ** 2 - identity)
        matrix_zero((identity - gamma[mu]) * (identity + gamma[mu]))
        matrix_zero((identity + gamma[mu]) * (identity - gamma[mu]))
        matrix_zero((identity - gamma[mu]) ** 2
                    + (identity + gamma[mu]) ** 2 - 4 * identity)
        for nu in range(4):
            matrix_zero(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu]
                        - (2 * identity if mu == nu else sp.zeros(4)))
    GROUPS['full_directional_hopping_coefficients'] = {
        'directions': 4,
        'all_spinor_positions': 4,
        'unitary_transport_reduction': 'exact',
    }


def noncommutative_disk_identities():
    mass = sp.symbols('mass', positive=True)
    operator, adjoint = sp.symbols('operator adjoint', commutative=False)
    hermitian = (operator + adjoint) / 2

    # Both positive decompositions are free noncommutative identities.
    scalar_zero((mass + 8) * hermitian - adjoint * operator
                - mass * ((mass + 8) - hermitian)
                - 16 + ((mass + 4) - adjoint) * ((mass + 4) - operator))
    scalar_zero(adjoint * operator - mass * hermitian
                - mass * (hermitian - mass)
                - (adjoint - mass) * (operator - mass))

    # Equation (7a), multiplied by the original full D^dagger and D.
    denominator = mass * (mass + 8)
    scalar_zero(16 * adjoint * operator
                - (denominator - (mass + 4) * adjoint)
                  * (denominator - (mass + 4) * operator)
                - denominator * (16 - ((mass + 4) - adjoint)
                                       * ((mass + 4) - operator)))

    # Expansion of the inverse-ball congruence for the complete current.
    contact = sp.symbols('contact', positive=True)
    center = (mass + 4) / denominator
    radius = 4 / denominator
    scalar_zero(center ** 2 - radius ** 2 - 1 / denominator)
    original_square = (adjoint - contact * center) * (operator - contact * center)
    original_square -= (contact * radius) ** 2
    multiplied_inverse_square = (
        contact ** 2 - contact * (mass + 4) * (operator + adjoint)
        + denominator * adjoint * operator
    )
    scalar_zero(denominator * original_square - multiplied_inverse_square)

    GROUPS['nonnormal_Wilson_and_composite_operator_disks'] = {
        'free_noncommutative_identities': 5,
        'normality_assumed': False,
    }


def complete_source_charge_and_contact(gamma, charge):
    planes = list(itertools.combinations(range(4), 2))
    fields = [[sp.symbols(f'F_{color}_{mu}{nu}', real=True)
               for mu, nu in planes] for color in range(3)]
    full_curvature = [sum((field * gamma[mu] * gamma[nu]
                          for field, (mu, nu) in zip(row, planes)), sp.zeros(4))
                      for row in fields]
    for curvature in full_curvature:
        matrix_zero(curvature.H + curvature)
        matrix_zero(curvature.T * charge + charge * curvature)

    # All three original color rows and all six planes remain present.
    full_row = full_curvature[0].row_join(full_curvature[1]).row_join(full_curvature[2])
    full_charge = sp.kronecker_product(sp.eye(3), charge)
    matrix_zero(full_charge.inv() * full_row.T * charge - full_row.H)

    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    scalar_contact = sum(field ** 2 for row in fields for field in row)
    pseudoscalar = 0
    for row in fields:
        antisymmetric = {}
        for field, (mu, nu) in zip(row, planes):
            antisymmetric[mu, nu] = field
            antisymmetric[nu, mu] = -field
        for indices in itertools.permutations(range(4)):
            mu, nu, rho, sigma = indices
            pseudoscalar += sp.LeviCivita(*indices) * antisymmetric[mu, nu] * antisymmetric[rho, sigma] / 4
    matrix_zero(full_row * full_row.H
                - scalar_contact * sp.eye(4) + pseudoscalar * gamma5)
    GROUPS['complete_current_charge_sign_and_Clifford_contact'] = {
        'colors': 3,
        'curvature_planes_per_color': 6,
        'uncontracted_spinor_positions': 4,
        'independent_real_curvatures': 18,
        'pseudoscalar_retained_before_reflection': True,
    }


def pfaffian_reality_and_reflection(gamma, charge):
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    reality = gamma5 * charge
    matrix_zero(charge.conjugate() - charge)
    matrix_zero(charge.T + charge)
    matrix_zero(charge ** 2 + sp.eye(4))
    assert reality.det() == 1
    matrix_zero(reality.T * charge * reality - charge)
    for direction in gamma:
        matrix_zero(reality * direction.conjugate() * reality.inv() - direction)

    for spatial_axis in range(1, 4):
        reflection = sp.I * gamma5 * gamma[spatial_axis]
        assert reflection.det() == 1
        matrix_zero(reflection.T * charge * reflection - charge)
        matrix_zero(reflection * gamma5 * reflection.inv() + gamma5)
        for mu in range(4):
            matrix_zero(reflection * gamma[mu] * reflection.inv()
                        - (-gamma[mu] if mu == spatial_axis else gamma[mu]))
    GROUPS['original_Pfaffian_reality_and_spatial_reflection'] = {
        'full_reality_congruence': 'exact',
        'spatial_reflections': 3,
        'full_charge_orientation_preserved': True,
    }


def verify_immutable_inputs():
    registry = json.loads((ROOT / 'source_registry.json').read_text())
    verified = []
    for source in registry['sources']:
        content = (ROOT / source['cached_path']).read_bytes()
        assert len(content) == source['bytes'], source['path']
        digest = hashlib.sha256(content).hexdigest()
        assert digest == source['sha256'], source['path']
        git_blob = hashlib.sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest()
        assert git_blob == source['git_blob'], source['path']
        verified.append({'path': source['path'], 'git_blob': git_blob, 'sha256': digest})
    return verified


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    arguments = parser.parse_args()
    verified = verify_immutable_inputs()
    gamma, charge = full_clifford_matrices()
    full_directional_hopping(gamma)
    noncommutative_disk_identities()
    complete_source_charge_and_contact(gamma, charge)
    pfaffian_reality_and_reflection(gamma, charge)
    assert len(GROUPS) == 4
    report = {
        'status': 'PASS',
        'exact_mathematical_check_groups': len(GROUPS),
        'groups': GROUPS,
        'input_pin_checks_separate_from_mathematical_groups': verified,
        'full_interacting_integral_executed': False,
        'separated_time_bound_or_mass_sign_claimed': False,
        'score_increment_claimed': 0,
        'proof_sha256': hashlib.sha256((ROOT / 'full_spacetime_current_coercivity.md').read_bytes()).hexdigest(),
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    serialized = json.dumps(report, indent=2) + '\n'
    if arguments.output:
        arguments.output.write_text(serialized)
    print(serialized, end='')


if __name__ == '__main__':
    main()
