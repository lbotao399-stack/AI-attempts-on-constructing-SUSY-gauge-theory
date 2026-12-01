"""Exact auxiliary replay for the full canonical source-metric proof.

The analytic theorem uses all Wilson modes. This two-mode Fock calculation
only verifies the displayed matrix/conjugation identities and source sign.
"""

import json
from pathlib import Path

import sympy as sp


def assert_zero(matrix):
    assert matrix.applyfunc(sp.simplify) == sp.zeros(*matrix.shape)


def replay():
    identity = sp.eye(4)
    annihilators = []
    for index in range(2):
        operator = sp.zeros(4)
        for mask in range(4):
            if mask & (1 << index):
                sign = (-1) ** ((mask & ((1 << index) - 1)).bit_count())
                operator[mask ^ (1 << index), mask] = sign
        annihilators.append(operator)

    metric = sp.diag(sp.Rational(1, 2), sp.Integer(2))
    pairing = sp.Matrix([[0, sp.Rational(3, 2)], [-sp.Rational(3, 2), 0]])
    lower = sp.eye(4)
    lower[2:, :2] = pairing
    middle = sp.diag(metric.inv(), metric.T)
    coefficient_conjugation = lower.T * middle * lower
    expected_inverse = sp.BlockMatrix([
        [metric, -metric * pairing.T],
        [-pairing * metric, metric.T.inv() + pairing * metric * pairing.T],
    ]).as_explicit()
    assert_zero(coefficient_conjugation.inv() - expected_inverse)

    pair_exponential = identity - sp.Rational(3, 2) * annihilators[0] * annihilators[1]
    exterior_metric = sp.diag(1, sp.Rational(1, 2), 2, 1)
    density = pair_exponential * exterior_metric * pair_exponential.T
    root = sp.zeros(4)
    root[0, 0] = sp.Rational(17, 10)
    root[0, 3] = root[3, 0] = sp.Rational(3, 5)
    root[3, 3] = sp.Rational(4, 5)
    root[1, 1] = sp.sqrt(2) / 2
    root[2, 2] = sp.sqrt(2)
    assert_zero(root * root - density)
    assert all(value.is_positive for value in root.eigenvals())

    transformed = [(root.inv() * operator * root).applyfunc(sp.simplify)
                   for operator in annihilators]
    for first in range(2):
        for second in range(2):
            assert_zero(transformed[first] * transformed[second]
                        + transformed[second] * transformed[first])
            assert_zero(transformed[first] * transformed[second].T
                        + transformed[second].T * transformed[first]
                        - metric[first, second] * identity)

    canonical = annihilators + [operator.T for operator in annihilators]
    source_operators = transformed + [operator.T for operator in transformed]
    coefficients = sp.Matrix([
        [sp.simplify(sp.trace(base.T * operator) / 2) for base in canonical]
        for operator in source_operators
    ])
    for row, operator in zip(coefficients.tolist(), source_operators):
        assert_zero(sum((value * base for value, base in zip(row, canonical)), sp.zeros(4))
                    - operator)
    assert_zero(coefficients * coefficients.T - sp.diag(metric, metric.T))

    positive_scalar = sum((operator * operator.T for operator in transformed), sp.zeros(4))
    vacuum = root.inv() * sp.Matrix([1, 0, 0, 0])
    assert_zero(positive_scalar * vacuum - sp.trace(metric) * vacuum)
    assert set(positive_scalar.eigenvals()) == {
        sp.Integer(0), sp.Rational(1, 2), sp.Integer(2), sp.Rational(5, 2)
    }
    source_scalar = -positive_scalar
    direct_source_scalar = -root.inv() * sum(
        (operator * density * operator.T for operator in annihilators), sp.zeros(4)
    ) * root.inv()
    assert_zero(source_scalar - direct_source_scalar)

    # Exact physical scaling identities, with no sampled floating-point values.
    spacing, side, mass = sp.symbols('a R m', positive=True)
    assert sp.simplify(spacing**3 * spacing**(-3) - 1) == 0
    assert sp.simplify(6 * (side / spacing)**3 / (mass + 7)
                       - 6 * side**3 / ((mass + 7) * spacing**3)) == 0
    assert sp.Rational(1, 1) / (1-sp.Rational(1, 2592)) == sp.Rational(2592, 2591)

    return {
        'arithmetic': 'exact SymPy rational and square-root arithmetic',
        'scope': 'auxiliary two-mode identities; full Wilson theorem is the written proof',
        'mode_count': 2,
        'one_particle_metric': [['1/2', '0'], ['0', '2']],
        'pairing_12': '3/2',
        'density_positive_square_root_vacuum_block': [['17/10', '3/5'], ['3/5', '4/5']],
        'full_source_gram_diagonal': ['1/2', '2', '1/2', '2'],
        'positive_scalar_eigenvalues': ['0', '1/2', '2', '5/2'],
        'scalar_norm': '5/2',
        'common_mass_interval_linear_constant_squared': '2592/2591',
        'checks': {
            'ordered_block_inverse': True,
            'positive_density_square_root': True,
            'all_annihilator_anticommutators': True,
            'full_mixed_source_gram': True,
            'coincident_source_sign': True,
            'scalar_vacuum_eigenvector': True,
            'physical_spacing_identities': True,
        },
    }


if __name__ == '__main__':
    receipt = replay()
    target = Path(__file__).with_name('certificate.json')
    if target.exists():
        assert json.loads(target.read_text()) == receipt
    print(json.dumps(receipt, indent=2, sort_keys=True))
