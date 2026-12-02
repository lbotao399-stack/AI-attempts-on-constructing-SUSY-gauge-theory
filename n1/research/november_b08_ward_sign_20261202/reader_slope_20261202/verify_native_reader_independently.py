#!/usr/bin/env python3
"""Independent exact native-frame and complete thermal-reader checks.

Every fixture retains all six CAR modes, all 64 Fock states, all four
spinor outputs, the complete ordinary partition and both thermal arcs.
The finite Gaussian fixtures are not an interacting Wilson gauge law.
No author checker or old mathematical assertions are imported.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import platform

import sympy as s


GROUPS = Counter()


def check(value, group):
    if not bool(value):
        raise AssertionError(group)
    GROUPS[group] += 1


def equal(left, right, group):
    if isinstance(left, s.MatrixBase) or isinstance(right, s.MatrixBase):
        check(all(s.expand(x) == 0 for x in s.Matrix(left) - s.Matrix(right)), group)
    else:
        check(s.cancel(s.expand(left - right)) == 0, group)


def adjoint(value):
    return value.conjugate().T


def annihilator(mode):
    value = s.zeros(64)
    for column in range(64):
        if column & (1 << mode):
            row = column ^ (1 << mode)
            value[row, column] = (-1) ** (column & ((1 << mode) - 1)).bit_count()
    return value


def spin_action(matrix, source):
    return [sum((matrix[a, b] * source[b] for b in range(4)), s.zeros(64))
            for a in range(4)]


def add_sources(left, right, left_coefficient=1, right_coefficient=1):
    return [left_coefficient * left[a] + right_coefficient * right[a]
            for a in range(4)]


def source_norm(source):
    return sum((adjoint(column) * column).trace() for column in source)


def ordered_table(left, right, spin_weight):
    # These are all 4096 ordered states, including zeros; no state is deleted.
    return [[s.expand(sum(s.conjugate(left[a][r, q]) * spin_weight[a, b]
                         * right[b][r, q]
                         for a in range(4) for b in range(4)))
             for q in range(64)] for r in range(64)]


def reading(table, eigenvalues, period, time):
    partition = sum(value ** period for value in eigenvalues)
    return s.cancel(sum(table[r][q] * eigenvalues[r] ** time
                        * eigenvalues[q] ** (period - time)
                        for r in range(64) for q in range(64))
                    / (period ** 3 * partition))


def paired_derivative(table, eigenvalues, period, time):
    partition = sum(value ** period for value in eigenvalues)
    return s.cancel(sum(table[r][q] * eigenvalues[r] ** time
                        * eigenvalues[q] ** (period - time)
                        * (eigenvalues[r] / eigenvalues[q]
                           - eigenvalues[q] / eigenvalues[r]) / 2
                        for r in range(64) for q in range(64))
                    / (period ** 3 * partition))


def matrices():
    pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    zero = s.zeros(2)
    gamma0 = s.diag(1, 1, -1, -1)
    spatial = [zero.row_join(s.I * p).col_join((-s.I * p).row_join(zero))
               for p in pauli]
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    coherent_adjoint = -charge * gamma0
    frame = s.sqrt(2) / 2 * s.eye(2).row_join(-s.eye(2)).col_join(
        s.eye(2).row_join(s.eye(2)))
    equal(frame * adjoint(frame), s.eye(4), 'complete native reader frame unitary')
    equal(frame * gamma0 * adjoint(frame), zero.row_join(s.eye(2)).col_join(
        s.eye(2).row_join(zero)), 'native temporal Clifford transforms completely')
    equal(coherent_adjoint * adjoint(coherent_adjoint), s.eye(4),
          'complete native coherent adjunction unitary')
    equal(coherent_adjoint * gamma0 + gamma0 * coherent_adjoint, s.zeros(4),
          'native coherent adjunction reverses temporal readout')
    for i in range(4):
        for j in range(4):
            left = [gamma0] + spatial
            equal(left[i] * left[j] + left[j] * left[i],
                  2 * s.eye(4) if i == j else s.zeros(4),
                  'complete native Clifford algebra')
    return pauli, spatial, gamma0, epsilon, coherent_adjoint, frame


def complete_sources(spatial, gamma0, epsilon):
    annihilators = [annihilator(mode) for mode in range(6)]
    for i in range(6):
        for j in range(6):
            equal(annihilators[i] * adjoint(annihilators[j])
                  + adjoint(annihilators[j]) * annihilators[i],
                  s.eye(64) if i == j else s.zeros(64),
                  'complete six mode CAR contacts')
    # All three colour entries and all three spatial planes are nonzero.
    coefficients = s.Matrix([[1, 2, 3], [2, -1, 1], [3, 1, -2]]) / 7
    electric = [s.zeros(64) for _ in range(4)]
    magnetic = [s.zeros(64) for _ in range(4)]
    for colour in range(3):
        lower = [annihilators[2 * colour + spin] / 2 for spin in range(2)]
        upper = [sum((epsilon[a, b] * adjoint(lower[b]) for b in range(2)),
                     s.zeros(64)) for a in range(2)]
        full_lambda = upper + lower
        for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
            magnetic_part = spin_action(spatial[j] * spatial[k], full_lambda)
            # The scalar i is an explicit skew coefficient, ensuring the
            # complete electric Clifford source has the native adjunction.
            # It is not declared to be the physical Haar derivative.
            electric_part = spin_action(s.I * gamma0 * spatial[i], full_lambda)
            for a in range(4):
                magnetic[a] += coefficients[i, colour] * magnetic_part[a]
                electric[a] += coefficients[i, colour] * electric_part[a]
    check(all(value != 0 for value in coefficients), 'all original colour plane coefficients present')
    return electric, magnetic


def adjunction_and_filled_state(electric, magnetic, gamma0, coherent_adjoint, frame):
    full = s.zeros(64, 1)
    full[63, 0] = 1
    for source in [electric, magnetic]:
        reflected = spin_action(coherent_adjoint, source)
        for a in range(4):
            equal(adjoint(source[a]), reflected[a], 'all native source adjunction rows')
        rotated = spin_action(frame, source)
        rotated_adjoint = s.conjugate(frame) * coherent_adjoint * adjoint(frame)
        reflected_rotated = spin_action(rotated_adjoint, rotated)
        for a in range(4):
            equal(adjoint(rotated[a]), reflected_rotated[a],
                  'all coherently transformed source adjunction rows')
    electric_test = [adjoint(column) * full for column in electric]
    magnetic_test = [adjoint(column) * full for column in magnetic]
    for a in range(2):
        equal(electric_test[a], s.zeros(64, 1), 'entire filled electric test upper rows vanish')
        equal(magnetic_test[a + 2], s.zeros(64, 1), 'entire filled magnetic test lower rows vanish')
    for source, expected in [(electric, -1), (magnetic, 1)]:
        test = [adjoint(column) * full for column in source]
        transformed = spin_action(gamma0, source)
        for a in range(4):
            equal(adjoint(transformed[a]) * full, expected * test[a],
                  'filled source readout is signed rather than orthogonal')
        norm = sum((adjoint(value) * value)[0] for value in test)
        check(norm > 0, 'complete native filled source test nonzero')
        rotated = spin_action(frame, source)
        rotated_gamma = frame * gamma0 * adjoint(frame)
        transformed_rotated = spin_action(rotated_gamma, rotated)
        mixed = sum((adjoint(adjoint(rotated[a]) * full)
                     * (adjoint(transformed_rotated[a]) * full))[0]
                    for a in range(4))
        equal(mixed, expected * norm, 'reader frame preserves the actual nonzero filled overlap')
    coefficient_tests = [(1, 2, 3, 4), (1, s.I, -s.I, 2),
                         (1, 2, 1, -2), (1, 2, -1, 2),
                         (1 + s.I, 2 - s.I, 3 * s.I, -1),
                         (s.Rational(1, 3), s.I / 5, -s.I / 7, 2)]
    for coefficients in coefficient_tests:
        columns = [electric, magnetic, spin_action(gamma0, electric),
                   spin_action(gamma0, magnetic)]
        source = [sum((coefficients[j] * columns[j][a] for j in range(4)),
                      s.zeros(64)) for a in range(4)]
        reflected_coefficients = [s.conjugate(coefficients[0]),
                                  s.conjugate(coefficients[1]),
                                  -s.conjugate(coefficients[2]),
                                  -s.conjugate(coefficients[3])]
        reflected_source = [sum((reflected_coefficients[j] * columns[j][a]
                                 for j in range(4)), s.zeros(64)) for a in range(4)]
        equal(source_norm(source), source_norm(reflected_source),
              'full Hilbert Schmidt norm invariant under complete adjunction')
        minus_plus = [coefficients[0] - coefficients[2], coefficients[1] + coefficients[3]]
        plus_minus = [coefficients[0] + coefficients[2], coefficients[1] - coefficients[3]]
        for a in range(4):
            expected = (s.conjugate(minus_plus[0]) * electric_test[a]
                        + s.conjugate(minus_plus[1]) * magnetic_test[a])
            equal(adjoint(source[a]) * full, expected,
                  'whole native filled test keeps both actual coefficient combinations')
        equal(sum(s.conjugate(x) * x for x in minus_plus + plus_minus),
              2 * sum(s.conjugate(x) * x for x in coefficients),
              'two complete adjunction tests recover all four coefficients')
    return len(coefficient_tests)


def complete_thermal_checks(electric, magnetic, gamma0, coherent_adjoint, frame):
    q = s.Rational(1, 4)
    eigenvalues = [q ** state.bit_count() for state in range(64)]
    identity = s.eye(4)
    electric_table = ordered_table(electric, electric, identity)
    magnetic_table = ordered_table(magnetic, magnetic, identity)
    magnetic_readout = ordered_table(magnetic, magnetic, gamma0)
    equal(s.Matrix(electric_table), s.Matrix(magnetic_table),
          'all ordered electric magnetic norm entries agree in native fixture')
    scalar = s.cancel(source_norm(magnetic) / 64)
    equal(scalar, s.Rational(17, 49), 'complete native CAR scalar from every colour and plane')
    details = []
    for period in [36, 39, 42, 60]:
        time = period // 3
        partition = sum(value ** period for value in eigenvalues)
        equal(partition, (1 + q ** period) ** 6, 'full 64 state ordinary thermal partition')
        original = reading(magnetic_table, eigenvalues, period, time)
        expected = scalar * (q ** time + q ** (period - time)) / (period ** 3 * (1 + q ** period))
        equal(original, expected, 'complete native magnetic two orientation reading')
        magnetic_c1 = reading(magnetic_readout, eigenvalues, period, time)
        equal(magnetic_c1, scalar * (q ** time - q ** (period - time))
              / (period ** 3 * (1 + q ** period)), 'native temporal readout orientation difference')
        for electric_coefficient in [s.Integer(1), s.Rational(1, 2), q ** period]:
            source = add_sources(electric, magnetic, electric_coefficient, 1)
            norm_table = ordered_table(source, source, identity)
            readout_table = ordered_table(source, source, gamma0)
            c2 = reading(norm_table, eigenvalues, period, time)
            c1 = reading(readout_table, eigenvalues, period, time)
            d2 = (reading(norm_table, eigenvalues, period, time + 1)
                  - reading(norm_table, eigenvalues, period, time - 1)) / 2
            d1 = (reading(readout_table, eigenvalues, period, time + 1)
                  - reading(readout_table, eigenvalues, period, time - 1)) / 2
            equal(d2, paired_derivative(norm_table, eigenvalues, period, time),
                  'complete centered ordinary reader derivative')
            equal(d1, paired_derivative(readout_table, eigenvalues, period, time),
                  'complete centered temporal reader derivative')
            equal(c2, (1 + electric_coefficient ** 2) * original,
                  'complete current electric magnetic norm without omitted interference')
            equal(c1, (1 - electric_coefficient ** 2) * magnetic_c1,
                  'complete current native readout without omitted interference')
            check(-d2 > 0, 'strict ordinary current slope in full native fixture')
            wronskian = s.cancel(c1 * d1 - c2 * d2)
            expected_wronskian = (4 * electric_coefficient ** 2 * scalar ** 2
                                  * (1 / q - q) / 2
                                  * (q ** (2 * time) - q ** (2 * (period - time)))
                                  / (period ** 6 * (1 + q ** period) ** 2))
            equal(wronskian, expected_wronskian,
                  'complete two independent reader products give exact positive Wronskian')
            check(wronskian > 0,
                  'strict full Wronskian also does not imply positive Ward spin weight')
            equal(-d2 - abs(d1),
                  2 * scalar * (1 / q - q) / 2
                  * (electric_coefficient ** 2 * q ** time - q ** (period - time))
                  / (period ** 3 * (1 + q ** period)),
                  'exact original native Ward weight eigenvalue threshold')
            if electric_coefficient == q ** period:
                check(-d2 - abs(d1) < 0,
                      'strict ordinary slope does not imply positive Ward reader weight')
            else:
                check(-d2 - abs(d1) > 0,
                      'complete native adjunction allows strictly positive Ward reader weight')
            columns = [[electric_coefficient * x for x in electric], magnetic,
                       spin_action(gamma0, [electric_coefficient * x for x in electric]),
                       spin_action(gamma0, magnetic)]
            gram = s.zeros(4)
            for i in range(4):
                for j in range(4):
                    gram[i, j] = reading(ordered_table(columns[i], columns[j], identity),
                                         eigenvalues, period, time)
            equal(gram, adjoint(gram), 'complete four reader thermal Gram Hermitian')
            for size in range(1, 5):
                check(gram[:size, :size].det() > 0,
                      'all complete four reader principal minors strictly positive')
            # Explicit raw marked padding agrees with primitive arcs and
            # survives the canonical scalar det(B)=4^6 without changing Z.
            transfer = s.diag(*eigenvalues)
            marked = [transfer * x * transfer for x in source]
            marked_table = ordered_table(marked, marked, identity)
            padded = s.cancel(sum(marked_table[r][j]
                                   * eigenvalues[r] ** (time - 2)
                                   * eigenvalues[j] ** (period - time - 2)
                                   for r in range(64) for j in range(64))
                               / (period ** 3 * partition))
            equal(padded, c2, 'both original marked arcs and full source padding retained')
            scale = s.Integer(4) ** 6
            equal(scale ** (period - 4) * scale ** 4 / scale ** period, 1,
                  'complete canonical transfer scalar cancels only with original partition')
            rotated = spin_action(frame, source)
            transformed_gamma = frame * gamma0 * adjoint(frame)
            equal(s.Matrix(ordered_table(rotated, rotated, identity)), s.Matrix(norm_table),
                  'all native to reader ordinary ordered weights invariant')
            equal(s.Matrix(ordered_table(rotated, rotated, transformed_gamma)),
                  s.Matrix(readout_table), 'all native to reader temporal ordered weights invariant')
            details.append({'N': period, 't': time, 'electric_coefficient': str(electric_coefficient),
                            'strict_G_plus': True, 'positive_Ward_weight': electric_coefficient != q ** period,
                            'strict_original_Wronskian': True,
                            'full_Fock_states': 64, 'original_outputs': 4,
                            'ordered_states_per_trace': 4096,
                            'full_four_reader_Gram_positive': True})
    # Full current coercivity alone does not exclude a transfer commuting
    # with every current. This complete positive finite transfer has G+=0.
    all_one = [s.Integer(1)] * 64
    source = add_sources(electric, magnetic)
    table = ordered_table(source, source, identity)
    equal(paired_derivative(table, all_one, 36, 12), 0,
          'positive nonzero source norm alone does not imply a strict slope')
    check(reading(table, all_one, 36, 12) > 0,
          'commuting complete source norm remains strictly positive')
    return details


def source_audit(cache):
    manifest = json.loads(Path(__file__).with_name('native_reader_independent_sources.json').read_text())
    records = []
    for source in manifest['sources']:
        data = (cache / source['commit'] / source['path']).read_bytes()
        check(len(data) == source['bytes'], 'immutable native input byte count')
        check(hashlib.sha256(data).hexdigest() == source['sha256'], 'immutable native input SHA256')
        check(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
              == source['git_blob_sha1'], 'immutable native input Git blob')
        records.append(source)
    return records


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    inputs = source_audit(args.source_cache)
    _, spatial, gamma0, epsilon, coherent_adjoint, frame = matrices()
    electric, magnetic = complete_sources(spatial, gamma0, epsilon)
    coefficient_cases = adjunction_and_filled_state(electric, magnetic, gamma0, coherent_adjoint, frame)
    thermal_cases = complete_thermal_checks(electric, magnetic, gamma0, coherent_adjoint, frame)
    receipt = {
        'status': 'PASS', 'reviewer': 'OpenAI ChatGPT, GPT-6 Astra Pro, /root/null_reader_review',
        'exact_assertions': sum(GROUPS.values()), 'groups': dict(sorted(GROUPS.items())),
        'complete_native_fixture': {'CAR_modes': 6, 'full_Fock_states': 64, 'original_outputs': 4,
                                    'spatial_planes': 3, 'adjoint_colours': 3,
                                    'all_colour_plane_coefficients_nonzero': True,
                                    'native_temporal_gamma': 'diag(1,1,-1,-1)',
                                    'native_reader_unitary_applied_to_whole_source': True},
        'filled_state_coefficient_cases': coefficient_cases, 'thermal_cases': thermal_cases,
        'immutable_inputs': inputs,
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_manifest_sha256': hashlib.sha256(Path(__file__).with_name('native_reader_independent_sources.json').read_bytes()).hexdigest(),
        'python': platform.python_version(), 'sympy': s.__version__,
        'scope': 'Independent exact native Clifford/source-adjunction, filled-state coefficient repair, and complete finite thermal slope checks. The fixtures are not an interacting Wilson gauge integral or counterexample. No original physical slope or Ward sign, score increase, or Lean certification is claimed.'}
    args.output.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'status': 'PASS', 'exact_assertions': receipt['exact_assertions'],
                      'full_native_thermal_fixtures': len(thermal_cases)}, indent=2))


if __name__ == '__main__':
    main()
