#!/usr/bin/env python3
"""Exact universal algebra checks, with no physical endpoint evaluation.

Two method groups: full Clifford/source transformations, then complete
finite Grassmann reflection and graded contacts. The finite Grassmann
fixture is explicitly not an original Wilson regulator calculation.
Default execution is read-only; --write-receipt records the result.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
PIN = 'a00e789ab1062eeca85dc33fa8f1c42cccb71fce'


def equal(left, right):
    if isinstance(left, sp.MatrixBase):
        assert left.shape == right.shape
        assert all(sp.expand(x) == 0 for x in left - right)
    else:
        assert sp.expand(left - right) == 0


def sources():
    registry = json.loads((HERE / 'source_provenance.json').read_text())
    assert registry['input_commit'] == PIN
    for row in registry['sources']:
        data = (HERE / row['path']).read_bytes()
        assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == row['git_blob']
    return len(registry['sources'])


def spin_matrices():
    unit = sp.eye(2)
    zero = sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [zero.row_join(unit).col_join(unit.row_join(zero))]
    gamma += [zero.row_join(sp.I * s).col_join((-sp.I * s).row_join(zero)) for s in pauli]
    charge = gamma[0] * gamma[2]
    fifth = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    return gamma, charge, fifth


def clifford_sources():
    gamma, charge, fifth = spin_matrices()
    unit = sp.eye(4)
    for mu in range(4):
        for nu in range(4):
            equal(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu], 2 * (mu == nu) * unit)
        equal(gamma[mu].T * charge, -charge * gamma[mu])
    equal(charge.T, -charge)
    equal(fifth.T * charge, charge * fifth)
    equal(fifth * fifth, unit)
    axial = sp.I * fifth
    assert axial.det() == 1
    equal(axial.T * charge * axial, -charge)
    # Both original orientations of every hopping term. Scalar seam
    # signs and all site/color entries multiply these unchanged identities.
    for mu in range(4):
        for orientation in (-1, 1):
            original = -(unit + orientation * gamma[mu]) / 2
            reflected = (unit - orientation * gamma[mu]) / 2
            equal(axial.T * charge * original * axial, charge * reflected)
    for mu in range(4):
        for nu in range(mu + 1, 4):
            curvature = gamma[mu] * gamma[nu]
            equal(curvature * axial, axial * curvature)
            equal(curvature * gamma[0] * axial, -axial * curvature * gamma[0])
    for spatial in range(1, 4):
        equal(gamma[spatial] * axial, -axial * gamma[spatial])
    # An arbitrary full four-by-four source matrix, all 16 positions.
    matrix = sp.Matrix(4, 4, sp.symbols('g0:16'))
    signs = {}
    for source, matrix_sign in [('c', -1), ('s', 1), ('tau', 1)]:
        transformed = matrix_sign * fifth * matrix * fifth.T
        for index, readout in [(1, charge), (2, charge * gamma[0])]:
            expected = matrix_sign * (1 if index == 1 else -1)
            equal(sp.trace(readout * transformed), expected * sp.trace(readout * matrix))
            signs[f'{source}{index}'] = expected
    c1, c2, s1, s2, t1, t2 = sp.symbols('c1 c2 s1 s2 t1 t2')
    equal((-s2) * t1 - s1 * (-t2), -(s2 * t1 - s1 * t2))
    equal((-c1) * (-t2) - c2 * t1, c1 * t2 - c2 * t1)
    return {'group': 'complete_clifford_hopping_source_and_readout_signs',
            'original_spinor_positions': 4, 'curvature_planes': 6,
            'hopping_orientations_checked': 8, 'readout_signs': signs,
            'physical_endpoint_evaluated': False}


def clean(poly):
    result = {}
    for mask, value in poly.items():
        value = sp.expand(value)
        if value != 0:
            result[mask] = value
    return result


def add(left, right):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = result.get(mask, 0) + value
    return clean(result)


def scale(poly, scalar):
    return clean({mask: scalar * value for mask, value in poly.items()})


def multiply(left, right):
    result = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            swaps = sum((second & ((1 << bit) - 1)).bit_count()
                        for bit in range(first.bit_length()) if first & (1 << bit))
            result[first | second] = result.get(first | second, 0) + (-1) ** swaps * a * b
    return clean(result)


def exp_polynomial(poly, generators):
    result = {0: sp.Integer(1)}
    power = {0: sp.Integer(1)}
    for order in range(1, generators + 1):
        power = multiply(power, poly)
        if not power:
            break
        result = add(result, scale(power, sp.Rational(1, math.factorial(order))))
    return result


def quadratic(matrix, coefficient):
    return clean({(1 << i) | (1 << j): coefficient * (matrix[i, j] - matrix[j, i])
                  for i in range(matrix.rows) for j in range(i + 1, matrix.cols)})


def poly_equal(left, right):
    assert not add(left, scale(right, -1))


def complete_grassmann_contacts():
    gamma, charge, fifth = spin_matrices()
    unit = sp.eye(4)
    # Two formal positions, each with its entire four-spinor. These
    # matrices test the polynomial change-of-variable theorem; they are
    # not a lattice, a color reduction, or physical endpoint evidence.
    kinetic = sp.kronecker_product(sp.Matrix([[0, 1], [-1, 0]]),
                                  sum((a * g for a, g in zip((1, 2, 3, 5), gamma)), sp.zeros(4)))
    wilson = sp.kronecker_product(sp.Matrix([[3, -1], [-1, 2]]), unit)
    complete_charge = sp.diag(charge, charge)
    axial = sp.diag(sp.I * fifth, sp.I * fifth)
    assert axial.is_diagonal() and axial.det() == 1
    phases = [axial[i, i] for i in range(8)]
    insertion = exp_polynomial(quadratic(complete_charge * wilson, 1), 8)
    for mass in (sp.Rational(-1, 2592), 0, sp.Rational(1, 2592)):
        original = complete_charge * (kinetic + wilson + mass * sp.eye(8))
        opposite = complete_charge * (kinetic + wilson - mass * sp.eye(8))
        equal(original.T, -original)
        density = exp_polynomial(quadratic(original, -sp.Rational(1, 2)), 8)
        opposite_density = exp_polynomial(quadratic(opposite, -sp.Rational(1, 2)), 8)
        inserted = multiply(opposite_density, insertion)
        transformed_density = {mask: value * sp.prod(phases[i] for i in range(8) if mask & (1 << i))
                               for mask, value in density.items()}
        poly_equal(transformed_density, inserted)
        # Every source monomial, not selected Pfaffian entries.
        for mask in range(256):
            source = {mask: sp.Integer(1)}
            phase = sp.prod(phases[i] for i in range(8) if mask & (1 << i))
            equal(multiply(density, source).get(255, 0),
                  multiply(inserted, scale(source, phase)).get(255, 0))

    # Independent graded differentiation with an odd matrix variation.
    coefficients = sp.symbols('a0:6')
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    skew = sp.zeros(4)
    variation = sp.zeros(4)
    for index, (i, j) in enumerate(pairs):
        skew[i, j], skew[j, i] = coefficients[index], -coefficients[index]
        variation[i, j], variation[j, i] = index + 1, -index - 1
    generators = [{1 << i: sp.Integer(1)} for i in range(5)]
    even_variations = (2, -3, 5, 7)
    omega = quadratic(skew, 1)

    def odd_derivative(poly):
        result = {}
        for mask, value in poly.items():
            coefficient_response = sum(sp.diff(value, a) * (i + 1)
                                       for i, a in enumerate(coefficients))
            result = add(result, multiply({16: coefficient_response}, {mask: 1}))
            ordered = [i for i in range(5) if mask & (1 << i)]
            for position, i in enumerate(ordered):
                if i < 4:
                    result = add(result, {mask ^ (1 << i):
                                         (-1) ** position * value * even_variations[i]})
        return result

    contact = {}
    for i in range(4):
        for j in range(4):
            contact = add(contact, scale(generators[j], 2 * even_variations[i] * skew[i, j]))
            contact = add(contact, scale(multiply(multiply(generators[i], generators[4]), generators[j]),
                                         -variation[i, j]))
    poly_equal(odd_derivative(omega), contact)
    exponential = exp_polynomial(omega, 5)
    poly_equal(odd_derivative(exponential), multiply(exponential, contact))
    return {'group': 'complete_finite_grassmann_reflection_and_graded_contact',
            'auxiliary_grassmann_generators': 8,
            'all_source_monomials_per_case': 256,
            'exact_mass_cases': ['-1/2592', '0', '1/2592'],
            'graded_contact_generators': 5,
            'linear_and_cubic_terms_retained': True,
            'physical_endpoint_evaluated': False}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-receipt', action='store_true')
    arguments = parser.parse_args()
    source_count = sources()
    groups = [clifford_sources(), complete_grassmann_contacts()]
    bindings = [{'path': path.name, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
                for path in [HERE / 'complete_mass_reflection_defect.md',
                             HERE / 'verify_complete_mass_reflection.py',
                             HERE / 'source_provenance.json']]
    receipt = {'input_commit': PIN,
               'author': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
               'human_operator': 'Li Botao',
               'passed': True, 'exact_method_groups': len(groups), 'groups': groups,
               'provenance_input_copies': source_count,
               'provenance_is_additional_scientific_group': False,
               'physical_endpoint_values_evaluated': 0,
               'physical_current_margin_certified': False,
               'physical_tuning_certified': False,
               'new_completion_credit': 0, 'bindings': bindings}
    if arguments.write_receipt:
        (HERE / 'mass_reflection_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
