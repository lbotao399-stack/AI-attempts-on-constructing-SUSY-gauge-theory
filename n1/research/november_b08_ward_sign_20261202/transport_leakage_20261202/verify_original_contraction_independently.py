#!/usr/bin/env python3
"""Independent full-Fock and complete-trace checks of the original contraction.

This checker imports no author verifier. Its canonical Gaussian fixtures
retain all six modes and all 64 states. They are not Wilson quadrature.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import platform

import sympy as s

GROUPS: Counter[str] = Counter()


def check(value: object, group: str) -> None:
    if not bool(value):
        raise AssertionError(group)
    GROUPS[group] += 1


def clean(matrix: s.MatrixBase) -> s.SparseMatrix:
    return s.SparseMatrix(matrix.rows, matrix.cols,
                          {key: s.expand(value) for key, value in matrix.todok().items()
                           if s.expand(value) != 0})


def equal(left: object, right: object, group: str) -> None:
    if isinstance(left, s.MatrixBase) or isinstance(right, s.MatrixBase):
        difference = clean(s.SparseMatrix(left) - s.SparseMatrix(right))
        check(not difference.todok(), group)
    else:
        check(s.expand(left - right) == 0, group)


def adjoint(matrix: s.MatrixBase) -> s.SparseMatrix:
    return clean(matrix.conjugate().T)


def annihilator(mode: int) -> s.SparseMatrix:
    entries = {}
    for state in range(64):
        if state & (1 << mode):
            target = state ^ (1 << mode)
            entries[target, state] = (-1) ** ((state & ((1 << mode) - 1)).bit_count())
    return s.SparseMatrix(64, 64, entries)


def exterior(matrix: s.MatrixBase) -> s.SparseMatrix:
    occupations = [[j for j in range(6) if state & (1 << j)] for state in range(64)]
    entries = {}
    for target, rows in enumerate(occupations):
        for source, columns in enumerate(occupations):
            if len(rows) != len(columns):
                continue
            value = matrix.extract(rows, columns).det() if rows else s.Integer(1)
            if value != 0:
                entries[target, source] = value
    return s.SparseMatrix(64, 64, entries)


def ordered_number(matrix: s.MatrixBase, rows: list[s.SparseMatrix]) -> s.SparseMatrix:
    result = s.SparseMatrix(64, 64, {})
    for i in range(6):
        for j in range(6):
            if matrix[i, j] != 0:
                result += matrix[i, j] * rows[i].T * rows[j]
    return clean(result)


def spin_data() -> tuple[list[s.Matrix], s.Matrix, s.Matrix, s.Matrix]:
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    gamma0 = s.diag(1, 1, -1, -1)
    charge = s.zeros(4)
    charge[:2, 2:] = epsilon
    charge[2:, :2] = epsilon
    return pauli, epsilon, gamma0, -charge * gamma0


def complete_clovers(pauli: list[s.Matrix]) -> tuple[list[s.Matrix], list[s.Matrix]]:
    unit = s.eye(2)
    leaves = [s.Rational(1, 2) * (unit + s.I * sum(pauli, s.zeros(2))),
              s.Rational(3, 5) * unit + s.I * s.Rational(4, 5) * pauli[0],
              s.Rational(5, 13) * unit + s.I * s.Rational(12, 13) * pauli[1],
              s.Rational(8, 17) * unit + s.I * s.Rational(15, 17) * pauli[2]]
    frames = [unit,
              s.Rational(4, 5) * unit + s.I * s.Rational(3, 5) * pauli[2],
              s.Rational(12, 13) * unit + s.I * s.Rational(5, 13) * pauli[0]]
    curvatures, coefficients = [], []
    for frame in frames:
        equal(frame * frame.conjugate().T, unit, 'full spatial color transport unitarity')
        retained = [clean(frame * leaf * frame.conjugate().T) for leaf in leaves]
        for leaf in retained:
            equal(leaf * leaf.conjugate().T, unit, 'every full clover leaf unitary')
            equal(leaf.det(), 1, 'every full clover leaf determinant')
        curvature = clean(sum((leaf - leaf.conjugate().T for leaf in retained), s.zeros(2)) / 8)
        equal(curvature + curvature.conjugate().T, s.zeros(2), 'complete clover antiadjunction')
        equal(s.trace(curvature), 0, 'complete clover trace zero')
        color = s.Matrix([-2 * s.trace((-s.I * sigma / 2) * curvature) for sigma in pauli])
        check(all(s.im(x) == 0 for x in color), 'all original real adjoint curvature coefficients')
        equal(sum((color[j] * (-s.I * pauli[j] / 2) for j in range(3)), s.zeros(2)),
              curvature, 'original color generator normalization')
        equal((color.T * color)[0], 4 * s.trace(curvature.conjugate().T * curvature) / 2,
              'exact fundamental to adjoint curvature factor four')
        curvatures.append(curvature)
        coefficients.append(color)
    return curvatures, coefficients


def linear_spinor(rows: list[s.SparseMatrix], coefficients: list[s.Matrix],
                  pauli: list[s.Matrix], epsilon: s.Matrix) -> list[s.SparseMatrix]:
    lower = []
    for output in range(2):
        matrix = s.SparseMatrix(64, 64, {})
        for plane in range(3):
            for color in range(3):
                for spin in range(2):
                    matrix += s.I * pauli[plane][output, spin] * coefficients[plane][color] * rows[2 * color + spin]
        lower.append(clean(matrix))
    upper = [clean(sum((epsilon[a, b] * adjoint(lower[b]) for b in range(2)), s.zeros(64)))
             for a in range(2)]
    return upper + lower


def weighted_square(columns: list[s.SparseMatrix], weight: s.MatrixBase) -> s.SparseMatrix:
    total = s.SparseMatrix(64, 64, {})
    for a in range(4):
        for b in range(4):
            if weight[a, b] != 0:
                total += weight[a, b] * adjoint(columns[a]) * columns[b]
    return clean(total)


def canonical_source_checks() -> dict[str, object]:
    rows = [annihilator(i) for i in range(6)]
    unit = s.eye(64)
    for i in range(6):
        for j in range(6):
            equal(rows[i] * rows[j].T + rows[j].T * rows[i],
                  unit if i == j else s.zeros(64), 'complete six-mode canonical contacts')
            equal(rows[i] * rows[j] + rows[j] * rows[i], s.zeros(64),
                  'complete six-mode annihilation anticommutation')
    metric_half = s.Matrix([[1, s.Rational(1, 5), 0],
                            [s.Rational(1, 5), 1, s.Rational(1, 7)],
                            [0, s.Rational(1, 7), 1]])
    tangent_half = s.Matrix([[s.Rational(1, 9), 0, s.Rational(1, 11)],
                             [0, -s.Rational(1, 10), 0],
                             [s.Rational(1, 11), 0, s.Rational(1, 12)]])
    check(metric_half * tangent_half != tangent_half * metric_half,
          'noncommuting original number metric tangent')
    for matrix in [metric_half, 2 * s.eye(3) - metric_half ** 2,
                   metric_half ** 2 - s.Rational(2, 13) * s.eye(3)]:
        for size in [1, 2, 3]:
            check(matrix[:size, :size].det() > 0, 'exact endpoint number metric range')
    half6 = s.kronecker_product(metric_half, s.eye(2))
    tangent6 = s.kronecker_product(tangent_half, s.eye(2))
    number = half6.inv() ** 2
    half_exterior = exterior(half6)
    inverse_exterior = exterior(half6.inv())
    equal(half_exterior * inverse_exterior, unit, 'complete exterior inverse on all occupations')
    pairing = (1 + s.I) * rows[0] * rows[3] / 3 + (2 - s.I) * rows[1] * rows[4] / 5
    pairing_tangent = (2 + s.I) * rows[2] * rows[5] / 7
    equal(pairing * pairing_tangent, pairing_tangent * pairing,
          'complete even annihilation pairing commutation')
    equal(pairing ** 3, s.zeros(64), 'exact full nilpotent pairing order')
    pairing_factor = clean(unit - pairing + pairing ** 2 / 2)
    pairing_inverse = clean(unit + pairing + pairing ** 2 / 2)
    equal(pairing_factor * pairing_inverse, unit, 'full Gaussian pairing factor inverse')
    scalar = metric_half.det() ** (-2)
    factor = clean(scalar * pairing_factor * half_exterior)
    inverse_factor = clean(inverse_exterior * pairing_inverse / scalar)
    equal(inverse_factor * factor, unit, 'full canonical factor inverse')
    density = clean(factor * adjoint(factor))
    equal(density, adjoint(density), 'complete positive Gaussian density adjunction')
    check(density != s.diag(*density.diagonal()), 'non-diagonal complete Gaussian density')
    normalized = [clean(sum((half6[i, j] * rows[j] for j in range(6)), s.zeros(64)))
                  for i in range(6)]
    for i in range(6):
        equal(rows[i] * factor, factor * normalized[i],
              'original complete normalized annihilator order')
        equal(adjoint(factor) * rows[i].T, adjoint(normalized[i]) * adjoint(factor),
              'original complete normalized creator order')
    for i in range(6):
        for j in range(6):
            equal(normalized[i] * adjoint(normalized[j]) + adjoint(normalized[j]) * normalized[i],
                  (half6 ** 2)[i, j] * unit, 'full non-diagonal normalized CAR metric')
    pauli, epsilon, gamma0, reflected = spin_data()
    for sigma in pauli:
        equal((s.I * sigma) * epsilon, epsilon * (s.I * sigma).conjugate(),
              'original spatial Clifford coherent sign')
    curvatures, coefficients = complete_clovers(pauli)
    marked = linear_spinor(normalized, coefficients, pauli, epsilon)
    for a in range(4):
        equal(adjoint(marked[a]), sum((reflected[a, b] * marked[b] for b in range(4)), s.zeros(64)),
              'all four original coherent curvature source adjoints')
    direct_raw_lower = linear_spinor(rows, coefficients, pauli, epsilon)[2:]
    raw = [clean(sum((epsilon[a, b] * density * adjoint(direct_raw_lower[b]) for b in range(2)), s.zeros(64)))
           for a in range(2)] + [clean(column * density) for column in direct_raw_lower]
    for a in range(4):
        equal(raw[a], factor * marked[a] * adjoint(factor),
              'actual complete coherent curvature source before balancing')
    scalar_square = s.expand(2 * sum((color.T * metric_half ** 2 * color)[0] for color in coefficients))
    equal(weighted_square(marked, s.eye(4)), scalar_square * unit,
          'complete original color fermion contraction exact CAR scalar')
    equal(sum((column * adjoint(column) for column in marked), s.zeros(64)), scalar_square * unit,
          'complete reflected contraction exact same CAR scalar')
    lower_number = clean(sum((adjoint(column) * column for column in marked[2:]), s.zeros(64)))
    for G_plus, derivative in [(5, 3), (5, -3), (7, 0), (3, 3)]:
        weight = G_plus * s.eye(4) + derivative * gamma0
        result = weighted_square(marked, weight)
        equal(result, (G_plus + derivative) * scalar_square * unit - 2 * derivative * lower_number,
              'exact original Ward weighted full contraction')
        reflected_result = clean(sum((weight[a, b] * marked[b] * adjoint(marked[a])
                                      for a in range(4) for b in range(4) if weight[a, b] != 0), s.zeros(64)))
        equal(reflected_result, weighted_square(marked, G_plus * s.eye(4) - derivative * gamma0),
              'exact reflected Ward weight at the other endpoint')
    fundamental = sum(s.trace(curvature.conjugate().T * curvature) / 2 for curvature in curvatures)
    check(scalar_square <= 16 * fundamental, 'full endpoint fundamental contraction constant sixteen')
    check(scalar_square >= s.Rational(16, 13) * fundamental,
          'full endpoint fundamental contraction lower constant')

    number_tangent = ordered_number(tangent6 * half6.inv(), rows)
    scalar_log_tangent = -2 * s.trace(metric_half.inv() * tangent_half)
    factor_tangent = clean(-pairing_tangent * factor + scalar * pairing_factor * number_tangent * half_exterior
                           + scalar_log_tangent * factor)
    connection = clean(inverse_factor * factor_tangent)
    balanced_score = clean(connection + adjoint(connection))
    density_tangent = clean(factor_tangent * adjoint(factor) + factor * adjoint(factor_tangent))
    check(clean(density * density_tangent - density_tangent * density).todok(),
          'noncommuting full density derivative retained')
    equal(density_tangent, factor * balanced_score * adjoint(factor),
          'entire balanced density derivative exact factorization')
    raw_score_annihilators = []
    for i in range(6):
        raw_annihilator = clean(normalized[i] * balanced_score)
        raw_creator = clean(balanced_score * adjoint(normalized[i]))
        equal(rows[i] * density_tangent, factor * raw_annihilator * adjoint(factor),
              'complete differentiated annihilator source order')
        equal(density_tangent * rows[i].T, factor * raw_creator * adjoint(factor),
              'complete differentiated creator source order')
        normalized_tangent = clean(sum((tangent6[i, j] * rows[j] for j in range(6)), s.zeros(64)))
        equal(raw_annihilator - connection * normalized[i] - normalized[i] * adjoint(connection),
              normalized_tangent, 'full frame derivative retains both density contacts')
        equal(raw_creator - connection * adjoint(normalized[i]) - adjoint(normalized[i]) * adjoint(connection),
              adjoint(normalized_tangent), 'full creator frame derivative retains both contacts')
        raw_score_annihilators.append(raw_annihilator)
    changed = linear_spinor(raw_score_annihilators, coefficients, pauli, epsilon)
    three_flip_entries = sum(1 for column in changed for (target, source), value in column.todok().items()
                             if (target ^ source).bit_count() == 3 and value != 0)
    check(three_flip_entries > 0, 'complete color contraction retains differentiated cubic entries')
    return {'canonical_modes': 6, 'complete_fock_states': 64, 'complete_spinor_outputs': 4,
            'complete_clover_planes': 3, 'retained_oriented_terms_per_clover': 8,
            'exact_CAR_scalar': str(scalar_square), 'nonzero_three_occupation_changed_entries': three_flip_entries,
            'scope': 'Literal original balanced coherent contraction and full density derivative; no arc commuting or physical current-relative inference.'}


def diagonal_thermal_checks() -> dict[str, object]:
    pauli, epsilon, gamma0, reflected = spin_data()
    rows = [annihilator(i) for i in range(6)]
    color_numbers = [s.Integer(1), s.Rational(13, 2), s.Rational(1, 2)]
    normalized = [rows[i] / s.sqrt(color_numbers[i // 2]) for i in range(6)]
    # These unit color vectors are related by an exact real SO(3) rotation.
    # The number matrix is held fixed, so this is not a gauge transformation.
    first_coefficients = [s.Matrix([0, 1, 0]), s.zeros(3, 1), s.zeros(3, 1)]
    second_coefficients = [s.Matrix([1, 0, 0]), s.zeros(3, 1), s.zeros(3, 1)]
    first = linear_spinor(normalized, first_coefficients, pauli, epsilon)
    second = linear_spinor(normalized, second_coefficients, pauli, epsilon)
    for family, scalar in [(first, s.Rational(4, 13)), (second, s.Integer(2))]:
        equal(weighted_square(family, s.eye(4)), scalar * s.eye(64),
              'diagonal thermal complete contraction endpoint scalar')
        for a in range(4):
            equal(adjoint(family[a]), sum((reflected[a, b] * family[b] for b in range(4)), s.zeros(64)),
                  'diagonal thermal all coherent outputs retained')
    eigenvalues = [s.prod(color_numbers[j // 2] for j in range(6) if not state & (1 << j))
                   for state in range(64)]
    check(all(value > 0 for value in eigenvalues), 'all sixty four transfer eigenvalues positive')

    def trace_pair(family, weight, period, time):
        total = s.Integer(0)
        for a in range(4):
            for b in range(4):
                if weight[a, b] == 0:
                    continue
                left = family[a].todok()
                for (target, source), value in family[b].todok().items():
                    total += weight[a, b] * s.conjugate(left.get((target, source), 0)) * value * eigenvalues[source] ** (period - time) * eigenvalues[target] ** time
        return s.expand(total)

    cases = []
    for period in [36, 39, 48, 96]:
        time = period // 3
        partition = sum(value ** period for value in eigenvalues)
        check(partition > 0, 'same period full sixty four state partition')
        first_square = trace_pair(first, s.eye(4), period, time)
        second_square = trace_pair(second, s.eye(4), period, time)
        check(first_square > 0 and second_square > 0, 'both unshortened thermal arcs retained')
        equal(second_square, 2 * partition, 'zero energy source full original partition normalization')
        ratio = s.Rational(13, 2)
        expected_first = 2 * partition * (ratio ** time + ratio ** (period - time)) / (ratio * (ratio ** period + 1))
        equal(first_square, expected_first, 'complete spectral sum of contracted current')
        check(first_square <= s.Rational(4, 13) * partition, 'actual marked two arc upper endpoint bound')
        unscaled_ratio = s.expand(second_square / first_square)
        check(unscaled_ratio > 13, 'CAR contact comparison is not a two arc relative theorem')
        for derivative in [s.Integer(-3), s.Integer(3)]:
            weight = 5 * s.eye(4) + derivative * gamma0
            at_zero = trace_pair(first, weight, period, 0)
            at_period = trace_pair(first, weight, period, period)
            interior = trace_pair(first, weight, period, time)
            reflected_weight = 5 * s.eye(4) - derivative * gamma0
            equal(at_period, trace_pair(first, reflected_weight, period, 0),
                  'original reflected weighted endpoint trace')
            check(interior ** 3 <= at_zero ** 2 * at_period,
                  'actual full weighted two arc endpoint interpolation')
            check(interior / partition <= 16,
                  'weighted absolute bound keeps original partition')
        cases.append({'N': period, 't': time, 'full_transfer_states': 64,
                      'strict_unitary_color_two_arc_ratio_exceeds': '13'})
    return {'cases': cases,
            'scope': 'Consistent full canonical Gaussian diagonal-transfer diagnostic; original color coefficient rotation is not a simultaneous gauge transformation. No Wilson counterexample or Q-derived-slope claim.'}


def spatial_sum_checks() -> dict[str, object]:
    # The full nine-dimensional site/color space; no site or color is removed.
    color_rotations = [s.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 1]]),
                       s.Matrix([[1, 0, 0], [0, s.Rational(3, 5), s.Rational(4, 5)],
                                 [0, -s.Rational(4, 5), s.Rational(3, 5)]]),
                       s.Matrix([[s.Rational(5, 13), 0, s.Rational(12, 13)],
                                 [0, 1, 0], [-s.Rational(12, 13), 0, s.Rational(5, 13)]])]
    shift = s.zeros(9)
    for site, rotation in enumerate(color_rotations):
        equal(rotation.T * rotation, s.eye(3), 'full original real adjoint link orthogonality')
        equal(rotation.det(), 1, 'full original adjoint link orientation')
        target = (site + 1) % 3
        shift[3 * site:3 * site + 3, 3 * target:3 * target + 3] = rotation
    equal(shift.T * shift, s.eye(9), 'entire periodic spatial adjoint shift')
    curvature = s.Matrix(9, 3, lambda i, j: s.Rational((i + 1) * (j + 2) - 5, i + j + 3))
    equal(curvature.T * shift, (shift.T * curvature).T,
          'original full spatial color contraction reindexing')
    forward = shift - s.eye(9)
    backward = shift.T - s.eye(9)
    equal(forward.T * forward, 2 * s.eye(9) - shift - shift.T,
          'complete forward spatial product rule form')
    equal(backward.T * backward, 2 * s.eye(9) - shift - shift.T,
          'complete backward spatial product rule form')
    equal(curvature.T * (forward.T * forward - backward.T * backward), s.zeros(3, 9),
          'complete spatially summed product rule cancellation')
    smearing = s.diag(1, 1, 1, 2, 2, 2, 3, 3, 3)
    check(forward.T * smearing * forward != backward.T * smearing * backward,
          'nonconstant spatial smearing is not discarded')
    return {'complete_periodic_sites': 3, 'adjoint_colors_per_site': 3,
            'all_spatial_curvature_planes': 3,
            'scope': 'Exact coefficient identity before the full coherent map; temporal strip placement not inferred.'}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    canonical = canonical_source_checks()
    thermal = diagonal_thermal_checks()
    spatial = spatial_sum_checks()
    record = {'status': 'PASS', 'reviewer': 'OpenAI ChatGPT GPT-6 Astra Pro /root/null_reader_review',
              'exact_assertions': sum(GROUPS.values()), 'groups': dict(sorted(GROUPS.items())),
              'canonical_contraction': canonical, 'complete_thermal_diagnostic': thermal,
              'original_spatial_polynomial': spatial,
              'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'python': platform.python_version(), 'sympy': s.__version__,
              'scope': 'Independent exact full-source finite algebra; no imported author verifier, original interacting Wilson integral, all-cutoff physical Ward sign or score claim.'}
    rendered = json.dumps(record, ensure_ascii=False, indent=2) + '\n'
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end='')


if __name__ == '__main__':
    main()
