#!/usr/bin/env python3
"""Exact complete-CAR fixtures and constants; no physical integral."""

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as s


def annihilators(mode_count):
    size = 2 ** mode_count
    result = []
    for mode in range(mode_count):
        entries = {}
        for occupied in range(size):
            if occupied & (1 << mode):
                lower = (occupied & ((1 << mode) - 1)).bit_count()
                entries[(occupied ^ (1 << mode), occupied)] = (-1) ** lower
        result.append(s.SparseMatrix(size, size, entries))
    return result


def embedding(block, pair):
    factors = [s.eye(4), s.eye(4), s.eye(4)]
    factors[2 - pair] = block
    return s.SparseMatrix(s.kronecker_product(*factors))


def quadratic_fixture():
    c = annihilators(6)
    size = 64
    identity = s.eye(size)
    for left in range(6):
        for right in range(6):
            assert c[left] * c[right] + c[right] * c[left] == s.zeros(size)
            expected = identity if left == right else s.zeros(size)
            assert c[left] * c[right].T + c[right].T * c[left] == expected

    centered = s.zeros(size)
    for pair in range(3):
        a, b = c[2 * pair], c[2 * pair + 1]
        centered += (pair + 1) * (
            3 * (a.T * a + b.T * b - identity)
            + 2 * (a.T * b + b.T * a)
            + 4 * (a * b - a.T * b.T)
        )
    tangent = s.SparseMatrix(centered + 8 * identity)
    assert tangent == tangent.T

    powers = [sum((mode + 1) * ((occupied >> mode) & 1) for mode in range(6))
              for occupied in range(size)]
    square_root = s.diag(*(2 ** power for power in powers))
    density = square_root ** 2
    density_derivative = square_root * tangent * square_root
    square_root_derivative = s.SparseMatrix(size, size, {
        (row, column): value / (square_root[row, row] + square_root[column, column])
        for (row, column), value in density_derivative.todok().items()
    })
    assert (square_root * square_root_derivative
            + square_root_derivative * square_root) == density_derivative
    connection = s.SparseMatrix(
        square_root.inv() * square_root_derivative
        - square_root_derivative * square_root.inv()
    )
    multiplier_form = s.SparseMatrix(size, size, {
        (row, column): s.Rational(square_root[column, column] - square_root[row, row],
                                  square_root[column, column] + square_root[row, row]) * value
        for (row, column), value in tangent.todok().items()
    })
    assert connection == multiplier_form
    assert connection.T == -connection
    assert connection != s.zeros(size)

    # A scalar gauge-density derivative adds only a diagonal scalar to the
    # complete relative tangent and is killed exactly by this multiplier.
    shifted = tangent + s.Rational(7, 2) * identity
    scalar_shift_connection = s.SparseMatrix(size, size, {
        (row, column): s.Rational(square_root[column, column] - square_root[row, row],
                                  square_root[column, column] + square_root[row, row]) * value
        for (row, column), value in shifted.todok().items()
    })
    assert scalar_shift_connection == connection

    return c, s.SparseMatrix(centered), tangent, square_root, connection, s.diag(*powers)


def coefficient_matrix(operator, basis):
    size = operator.rows
    normalization = s.Rational(size, 2)
    rows = []
    for original in basis:
        commutator = operator * original - original * operator
        row = [s.trace(item.H * commutator) / normalization for item in basis]
        reconstructed = s.zeros(size)
        for coefficient, item in zip(row, basis):
            reconstructed += coefficient * item
        assert reconstructed == commutator
        rows.append(row)
    return s.Matrix(rows)


def full_quadratic_norm_check(fixture):
    c, centered, tangent, square_root, connection, logarithm_without_log_four = fixture
    basis = c + [item.T for item in c]
    tangent_matrix = coefficient_matrix(tangent, basis)
    connection_matrix = coefficient_matrix(connection, basis)
    log_matrix = coefficient_matrix(logarithm_without_log_four, basis)
    commutator = s.I * (logarithm_without_log_four * tangent
                       - tangent * logarithm_without_log_four)
    commutator_matrix = coefficient_matrix(commutator, basis)
    assert commutator_matrix == -s.I * (log_matrix * tangent_matrix - tangent_matrix * log_matrix)

    local_c = annihilators(2)
    a, b = local_c
    local_centered = (3 * (a.T * a + b.T * b - s.eye(4))
                      + 2 * (a.T * b + b.T * a)
                      + 4 * (a * b - a.T * b.T))
    assert sorted(local_centered.eigenvals()) == [-5, -2, 2, 5]
    full_from_blocks = sum((embedding((pair + 1) * local_centered, pair)
                            for pair in range(3)), s.zeros(64))
    assert full_from_blocks == centered
    full_spectrum = [a + 2 * b + 3 * c
                     for a, b, c in itertools.product((-5, -2, 2, 5), repeat=3)]
    assert len(full_spectrum) == 64
    assert min(full_spectrum) == -30 and max(full_spectrum) == 30
    assert max(abs(value + 8) for value in full_spectrum) == 38
    tangent_trace_norm = sum(abs(value) * multiplicity
                            for value, multiplicity in tangent_matrix.eigenvals().items())
    assert tangent_trace_norm == 120
    assert tangent_trace_norm / 4 == 30

    connection_blocks = []
    commutator_blocks = []
    connection_norm = s.Rational(0)
    commutator_norm_without_log_four = 0
    for pair in range(3):
        local_powers = [(2 * pair + 1) * (occupied & 1)
                        + (2 * pair + 2) * ((occupied >> 1) & 1)
                        for occupied in range(4)]
        local_square_root = [2 ** power for power in local_powers]
        local_tangent = (pair + 1) * local_centered
        local_connection = s.Matrix(4, 4, lambda row, column:
            s.Rational(local_square_root[column] - local_square_root[row],
                       local_square_root[column] + local_square_root[row])
            * local_tangent[row, column])
        connection_blocks.append(embedding(local_connection, pair))
        local_commutator = s.I * (
            s.diag(*local_powers) * local_tangent
            - local_tangent * s.diag(*local_powers))
        commutator_blocks.append(embedding(local_commutator, pair))
        connection_norm += max(abs(value) for value in (s.I * local_connection).eigenvals())
        commutator_norm_without_log_four += max(abs(value) for value in local_commutator.eigenvals())
    assert sum(connection_blocks, s.zeros(64)) == connection
    assert sum(commutator_blocks, s.zeros(64)) == commutator
    assert commutator_norm_without_log_four == 200
    commutator_trace_norm = sum(abs(value) * multiplicity
        for value, multiplicity in commutator_matrix.eigenvals().items())
    assert commutator_trace_norm / 4 == commutator_norm_without_log_four
    assert commutator_norm_without_log_four <= 2 * 6 * 30
    assert connection_norm < 24
    # The actual commutator norm is 200 log(4), so the analytic bound is
    # 50 log(4). The elementary log(4)>1 gives the exact sufficient check.
    assert connection_norm < 50
    return {
        'name': 'complete_64_state_quadratic_tangent_and_norm_calculation',
        'passed': True,
        'canonical_modes': 6,
        'full_fock_dimension': 64,
        'complete_linear_canonical_dimension': 12,
        'centered_quadratic_norm': '30',
        'uncentered_quadratic_norm': '38',
        'complete_coefficient_trace_norm': '120',
        'commutator_norm': '200 log(4)',
        'connection_norm': str(connection_norm),
        'scope': 'All 64 occupation states, all 12 canonical linear operators, all number and pairing terms, and the scalar tangent are retained. This is an algebra fixture, not a physical regulator.',
    }


def square_root_and_order_check(fixture):
    c, centered, tangent, square_root, connection, logarithm = fixture
    nonzero_order_differences = []
    for color in range(3):
        for spin in range(2):
            index = 2 * color + spin
            annihilation = square_root.inv() * c[index] * square_root
            creation = square_root * c[index].T * square_root.inv()
            assert annihilation.H == creation
            annihilation_connection = annihilation * connection
            creation_connection = connection * creation
            assert annihilation_connection != s.zeros(64)
            assert creation_connection != s.zeros(64)
            assert creation_connection != creation * connection
            nonzero_order_differences.append(index)
    assert len(nonzero_order_differences) == 6
    return {
        'name': 'exact_square_root_connection_and_both_full_coherent_orders',
        'passed': True,
        'scalar_gauge_density_tangent_cancels': True,
        'sylvester_identity_exact': True,
        'connection_anti_self_adjoint': True,
        'all_six_canonical_rows_tested': nonzero_order_differences,
        'scope': 'Every creator and annihilator ordering is tested on the full 64-state Fock space. No connection is moved through a source row.',
    }


def integral_and_original_constants_check():
    n = s.Symbol('n', integer=True, nonnegative=True)
    odd_reciprocal_sum = s.summation(1 / (2 * n + 1) ** 2, (n, 0, s.oo))
    assert odd_reciprocal_sum == s.pi ** 2 / 8
    integral_first_moment = s.simplify(odd_reciprocal_sum / (2 * s.pi ** 2))
    assert integral_first_moment == s.Rational(1, 16)
    assert 4 * integral_first_moment == s.Rational(1, 4)
    assert s.Rational(1, 4) * 2 * 12 == 6
    assert 2 * 3 * 3 * 6 == 108
    m = s.Symbol('m', real=True)
    kappa = 1 / (2 * (m + 4))
    assert s.factor(2 * kappa / (1 - 6 * kappa)) == 1 / (m + 1)
    assert s.factor((1 + 6 * kappa) / (2 * kappa)) == m + 7
    lower_mass = -s.Rational(1, 2592)
    upper_mass = s.Rational(1, 2592)
    assert 7 + lower_mass > 1 / (1 + lower_mass)
    assert 7 + lower_mass > 1 / (1 + upper_mass)
    assert 16 * (7 + lower_mass) == s.Rational(18143, 162)
    assert 6 / (1 + lower_mass) == s.Rational(15552, 2591)
    derivative = s.diff(s.log(16 * (m + 7)) / (1 + m), m)
    expected = ((1 + m) / (m + 7) - s.log(16 * (m + 7))) / (1 + m) ** 2
    assert s.simplify(derivative - expected) == 0
    return {
        'name': 'exact_sine_integral_coefficient_and_original_source_constants',
        'passed': True,
        'integral_u_over_sinh_2piu': '1/16',
        'connection_commutator_price': '1/4',
        'both_incident_bond_relative_density_price': '12/(1+m)',
        'connection_price': '6 log[16(m+7)]/(1+m)',
        'original_cap_uniform_price': '(15552/2591) log(18143/162)',
        'complete_point_current_connection_column_price': '108 log[16(m+7)]/[beta (1+m)^(3/2)]',
        'spatial_sum_multiplier': 'N^3',
        'scope': 'The exact scalar moment and constants are checked. The all-parameter sine identity and Gaussian operator-norm estimate are proved in the accompanying note.',
    }


def source_checks(registry, source_root):
    result = []
    for source in registry['sources']:
        data = (source_root / source['path']).read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        assert blob == source['git_blob']
        assert hashlib.sha256(data).hexdigest() == source['sha256']
        result.append({'path': source['path'], 'git_blob': blob, 'matched': True})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    registry = json.loads(Path(__file__).with_name('concurrent_source_registry.json').read_text())
    fixture = quadratic_fixture()
    groups = [full_quadratic_norm_check(fixture), square_root_and_order_check(fixture),
              integral_and_original_constants_check()]
    result = {
        'input_commit': registry['input_commit'],
        'input_tree': registry['input_tree'],
        'human_operator': registry['human_operator'],
        'author_agent': registry['author_agent'],
        'actual_ai': registry['actual_ai'],
        'primary_grouped_checks': groups,
        'primary_grouped_check_count': len(groups),
        'all_primary_checks_passed': all(group['passed'] for group in groups),
        'source_checks_excluded_from_primary_count': source_checks(registry, args.source_root),
        'physical_integral_evaluated': False,
        'mixed_current_sign_proved': False,
        'actual_tuned_mass_constructed': False,
        'score_increment': '0',
    }
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
