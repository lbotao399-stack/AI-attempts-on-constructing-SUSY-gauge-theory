#!/usr/bin/env python3
"""Independent exact checks of the six-plane angular contact lower bound.

No gauge integral is sampled. The inherited angular-density theorem is
an immutable analytic input; its hypotheses and use are reviewed separately.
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
    assert sp.cancel(sp.expand(expression)) == 0, str(expression)


def matrix_zero(matrix):
    for entry in matrix:
        scalar_zero(entry)


def leaf_bonds(word):
    vertex = [0] * 4
    result = []
    for axis, sign in word:
        if sign < 0:
            vertex[axis] -= 1
        result.append((tuple(vertex), axis, sign))
        if sign > 0:
            vertex[axis] += 1
    assert vertex == [0] * 4
    return result


def all_six_leaf_incidence():
    incidence = {}
    for mu, nu in itertools.combinations(range(4), 2):
        leaves = [
            ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
            ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
            ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
            ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
        ]
        target_vertex = tuple(1 if axis == mu else 0 for axis in range(4))
        occurrences = []
        for leaf, word in enumerate(leaves):
            for step, (vertex, axis, sign) in enumerate(leaf_bonds(word)):
                assert all(-1 <= coordinate <= 1 for coordinate in vertex)
                assert all(abs(vertex[coordinate] - target_vertex[coordinate]) <= 2
                           for coordinate in range(4))
                if vertex == target_vertex and axis == nu:
                    occurrences.append((leaf, step, sign))
        assert occurrences == [(0, 1, 1)]
        incidence[f'{mu}{nu}'] = {
            'variable_bond_start': target_vertex,
            'variable_bond_direction': nu,
            'occurrences': occurrences,
        }
    assert len(incidence) == 6
    GROUPS['all_six_original_clover_leaf_incidences'] = {
        'planes': incidence,
        'periodic_alias_exclusion': 'coordinate differences <=2, original N>=6',
        'closed_original_leaves': 24,
    }


def quaternion_geometry_and_adjoint_degree():
    q0 = sp.symbols('q0', real=True)
    u = sp.Matrix(sp.symbols('u1 u2 u3', real=True))
    n = sp.Matrix(sp.symbols('n1 n2 n3', real=True))
    parallel = sp.symbols('parallel', real=True)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    unitary = q0 * sp.eye(2) - sp.I * sum((u[i] * sigma[i] for i in range(3)), sp.zeros(2))
    quaternion_constraint = q0 ** 2 + u.dot(u) - 1
    matrix_zero(unitary * unitary.H - (quaternion_constraint + 1) * sp.eye(2))

    # Exact original clover coefficient: each leaf contributes u^j/2.
    generators = [-sp.I * matrix / 2 for matrix in sigma]
    matrix_zero((unitary - unitary.H) / 8
                - sum((u[j] * generators[j] / 2 for j in range(3)), sp.zeros(2)))
    rotation = sp.Matrix(3, 3, lambda row, column:
                         sp.expand(sp.trace(sigma[row] * unitary * sigma[column] * unitary.H) / 2))
    assert all(sp.Poly(entry, q0, *u).total_degree() <= 2 for entry in rotation)
    moved = rotation * n - n
    cross = u.cross(n)
    motion_identity = sp.expand(moved.dot(moved) - 4 * cross.dot(cross))
    scalar_zero(sp.rem(motion_identity, quaternion_constraint, q0))

    # For a fixed other-leaf sum parallel*n, the full vector is retained.
    matrix_zero((u + parallel * n).cross(n) - cross)
    unit_vector_constraint = n.dot(n) - 1
    distance_identity = sp.expand((u + parallel * n).dot(u + parallel * n)
                                  - cross.dot(cross) - (u.dot(n) + parallel) ** 2)
    scalar_zero(sp.rem(distance_identity, unit_vector_constraint, n[2]))

    GROUPS['full_color_quaternion_geometry_and_Wilson_link_degree'] = {
        'color_coordinates_retained': 3,
        'leaf_clover_coefficient': '1/2',
        'adjoint_entries_degree_at_most': 2,
        'endpoint_site_spin_color_positions': 2 * 4 * 3,
        'maximal_Pfaffian_matching_entries_using_bond': (2 * 4 * 3) // 2,
        'conditional_vacuum_Pfaffian_degree_bound': ((2 * 4 * 3) // 2) * 2,
        'adjoint_chord_squared': '4*|u cross n|^2',
        'full_clover_vector_sublevel_chord_radius': '4*sqrt(s)',
    }


def angular_probability_and_constants():
    density, s, root_beta = sp.symbols('density s root_beta', positive=True)
    scalar_zero((4 * sp.sqrt(s)) ** 2 / 4 - 4 * s)
    single_plane_lower = sp.integrate(1 - 4 * density * s, (s, 0, 1 / (4 * density)))
    scalar_zero(single_plane_lower - 1 / (8 * density))
    scalar_zero(64 * root_beta ** 2 - (4 + 6 * root_beta) ** 2
                - 4 * (7 * root_beta + 2) * (root_beta - 2))
    assert 2 ** (24 - 1) * 64 == 2 ** 29
    assert 8 * 2 ** 29 == 2 ** 32
    assert sp.Rational(6, 2 ** 32) == sp.Rational(3, 2 ** 31)
    assert 8 * sp.Rational(2 ** 31, 3) == sp.Rational(2 ** 34, 3)
    assert 4 * sp.Rational(2 ** 34, 3) == sp.Rational(2 ** 36, 3)
    GROUPS['integrated_angular_tail_and_six_plane_constants'] = {
        'sublevel_probability': '<=4*M*s for 0<=s<=1/4',
        'single_plane_mean_lower': '1/(8*M)',
        'six_plane_mean_lower': '3/(4*M)',
        'M_bound_for_beta_at_least_4': 'e*pi*2^29*49^4*beta',
        'actual_full_contact_lower': '3/(e*pi*2^31*49^4*beta)',
        'zero_mass_full_current_inverse_upper': 'e*pi*2^34*49^4*beta/3',
        'fixed_running_family_inverse_upper': 'e*pi*2^36*49^4*log(N)/3',
    }


def immutable_angular_input():
    path = ROOT.parent / 'contact/inputs/conditional_angular_density.md'
    content = path.read_bytes()
    git_blob = hashlib.sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest()
    sha256 = hashlib.sha256(content).hexdigest()
    assert git_blob == '0b2c221f2abd5a6dc5f7b3740922d7f1220f0f41'
    assert sha256 == 'a95908f28146e2761bcdccd206ca74aade6e7eeb900c8229c8f24ad0115516a5'
    return {
        'commit': '7a44ebc9390f7c99a4be9e8adf090a20d219eef2',
        'path': 'n1/research/wilson_bare_coupling_window/README.md',
        'packet_copy': 'contact/inputs/conditional_angular_density.md',
        'git_blob': git_blob,
        'sha256': sha256,
        'input_pin_counted_separately': True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    source = immutable_angular_input()
    all_six_leaf_incidence()
    quaternion_geometry_and_adjoint_degree()
    angular_probability_and_constants()
    assert len(GROUPS) == 3
    report = {
        'status': 'PASS',
        'exact_mathematical_check_groups': 3,
        'groups': GROUPS,
        'immutable_angular_input': source,
        'interacting_gauge_integral_executed': False,
        'original_separated_current_norm_or_numerator_sign_proved': False,
        'score_increment_claimed': 0,
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    serialized = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(serialized)
    print(serialized, end='')


if __name__ == '__main__':
    main()
