#!/usr/bin/env python3
"""Exact algebra checks for the complete complex and mixed temporal forms.

The finite full-Fock fixtures test implications of source adjunction;
they do not replace the original Wilson current or gauge integral.
The all-volume source theorem is in the accompanying proof.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


ASSERTIONS = 0


def require(condition, label):
    global ASSERTIONS
    if not bool(condition):
        raise AssertionError(label)
    ASSERTIONS += 1


def source_rows(first, second):
    return [second.H, -first.H, first, second]


def combine(electric, magnetic, first, second):
    return [first * electric[row] + second * magnetic[row]
            for row in range(4)]


def row_action(matrix, rows):
    return [sum((matrix[row, column] * rows[column]
                 for column in range(4)), sp.zeros(rows[0].rows))
            for row in range(4)]


def propagated(square_root, rows, period, twice_shift):
    before = square_root ** (period // 3 - 2 + twice_shift)
    after = square_root ** (period - period // 3 - 2 - twice_shift)
    return [before * row * after for row in rows]


def inner(left, right, multiplier=None):
    if multiplier is None:
        multiplier = sp.eye(left[0].rows)
    return sp.expand(sum((left[row].H * multiplier * right[row]).trace()
                         for row in range(4)))


def gram(square_root, electric, magnetic, period, twice_shift):
    columns = [propagated(square_root, source, period, twice_shift)
               for source in (electric, magnetic)]
    return sp.Matrix(2, 2, lambda row, column:
                     inner(columns[row], columns[column]))


def positive_two_by_two(matrix, label):
    require(matrix.H == matrix, label + ': Hermitian')
    require(matrix[0, 0] >= 0 and matrix[1, 1] >= 0,
            label + ': both diagonal entries')
    require(sp.expand(matrix.det()) >= 0, label + ': determinant')


def finite_full_source_checks():
    identity = sp.eye(4)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    adjunction = sp.BlockMatrix([[zero, epsilon], [-epsilon, zero]]).as_explicit()
    require(adjunction.T * adjunction == identity, 'complete unitary row adjunction')
    gamma_zero = sp.BlockMatrix([[zero, sp.eye(2)], [sp.eye(2), zero]]).as_explicit()
    require(gamma_zero * adjunction == -adjunction * gamma_zero,
            'original readout changes the row adjunction sign')

    annihilation = []
    for mode in range(2):
        operator = sp.zeros(4)
        for state in range(4):
            if state & (1 << mode):
                operator[state ^ (1 << mode), state] = (
                    -1) ** ((state & ((1 << mode) - 1)).bit_count())
        annihilation.append(operator)
    for first in range(2):
        for second in range(2):
            require(annihilation[first] * annihilation[second].H
                    + annihilation[second].H * annihilation[first]
                    == (identity if first == second else sp.zeros(4)),
                    'full two-mode canonical anticommutator')

    number = [operator.H * operator for operator in annihilation]
    electric = source_rows(
        annihilation[0] * (2 * identity + number[1])
        + sp.I * annihilation[1] * number[0],
        annihilation[1] * (identity + 3 * number[0]))
    magnetic = source_rows(
        annihilation[1] * (3 * identity - number[0])
        + annihilation[0].H * number[1],
        annihilation[0] * (identity + number[1])
        - sp.I * annihilation[1].H * number[0])
    full_current = combine(electric, magnetic, 1, 1)
    for source in (electric, magnetic, full_current):
        expected = row_action(adjunction, source)
        for row in range(4):
            require(source[row].H == expected[row], 'every complete real-source adjoint row')

    diagonal_root = sp.diag(1, sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4))
    rotation = sp.Matrix([[sp.Rational(3, 5), 0, 0, sp.Rational(4, 5)],
                          [0, 1, 0, 0], [0, 0, 1, 0],
                          [-sp.Rational(4, 5), 0, 0, sp.Rational(3, 5)]])
    require(rotation.T * rotation == identity, 'full rational change of basis is unitary')
    square_roots = (diagonal_root, rotation * diagonal_root * rotation.T)
    multiplier = sp.Matrix([[sp.Rational(1, 2), 0, 0, sp.Rational(1, 4)],
                            [0, sp.Rational(1, 3), 0, 0],
                            [0, 0, sp.Rational(1, 4), 0],
                            [sp.Rational(1, 4), 0, 0, sp.Rational(1, 2)]])
    for size in range(1, 5):
        require(multiplier[:size, :size].det() > 0, 'positive full multiplier')
        require((identity - multiplier)[:size, :size].det() > 0,
                'full multiplier bounded by identity')

    certificates = []
    for fixture, square_root in enumerate(square_roots):
        transfer = square_root ** 2
        require(any(transfer * row != row * transfer for row in full_current),
                'complete current does not commute with transfer')
        require(transfer * multiplier != multiplier * transfer,
                'positive multiplier does not commute with transfer')
        for period in (36, 39, 48):
            original = propagated(square_root, full_current, period, 0)
            original_norm = inner(original, original)
            require(original_norm > 0, 'nonzero original complete current norm')
            original_gram = gram(square_root, electric, magnetic, period, 0)
            exchanged_gram = gram(square_root, electric, magnetic, period, period // 3)
            require(exchanged_gram == original_gram.T, 'whole Gram transposes under arc exchange')
            reader_root = 2 * identity + gamma_zero
            reflected_reader_root = 2 * identity - gamma_zero
            require(reader_root ** 2 == 5 * identity + 4 * gamma_zero,
                    'positive frozen reader square root retains both full readouts')
            weighted_original = row_action(reader_root, original)
            reflected_weighted_original = row_action(reflected_reader_root, original)
            weighted_original_norm = inner(weighted_original, weighted_original)
            reflected_weighted_original_norm = inner(reflected_weighted_original,
                                                      reflected_weighted_original)
            require(reflected_weighted_original_norm <= 9 * weighted_original_norm,
                    'exact frozen reader condition number nine')

            four_sources = (electric, magnetic, row_action(gamma_zero, electric),
                            row_action(gamma_zero, magnetic))
            four_coefficients = (1 + sp.I, 2 - sp.I, -3 + sp.I, 1 + 2 * sp.I)
            four_source = [sum((four_coefficients[index] * four_sources[index][row]
                                for index in range(4)), sp.zeros(4))
                           for row in range(4)]
            adjoint_coefficients = tuple(sp.conjugate(value) * (1 if index < 2 else -1)
                                         for index, value in enumerate(four_coefficients))
            four_source_partner = [sum((adjoint_coefficients[index] * four_sources[index][row]
                                        for index in range(4)), sp.zeros(4))
                                   for row in range(4)]
            expected_partner_rows = row_action(adjunction, four_source_partner)
            for row in range(4):
                require((four_source[row].H - expected_partner_rows[row]).applyfunc(sp.expand)
                        == sp.zeros(4),
                        'full four-reader signed coefficient-conjugation involution')
            four_original = propagated(square_root, four_source, period, 0)
            four_partner_original = propagated(square_root, four_source_partner, period, 0)

            for twice_shift in (0, 2, 2 * (period // 12), period // 3):
                shifted_gram = gram(square_root, electric, magnetic, period, twice_shift)
                weight = sp.Rational(3 * twice_shift, period)
                positive_two_by_two((1 - weight) * original_gram
                                    + weight * original_gram.T - shifted_gram,
                                    'all complex coefficients satisfy exact interpolation form')
                positive_two_by_two(original_gram + original_gram.T
                                    - shifted_gram - shifted_gram.T,
                                    'complete conjugate-pair form contracts')
                current = propagated(square_root, full_current, period, twice_shift)
                require(inner(current, current) <= original_norm,
                        'actual real complete-source inward contraction')
                weighted_current = row_action(reader_root, current)
                weighted_current_norm = inner(weighted_current, weighted_current)
                require(weighted_current_norm
                        <= (1 - weight) * weighted_original_norm
                        + weight * reflected_weighted_original_norm,
                        'frozen full reader weight obeys its two-endpoint convex combination')
                # Raise the Holder inequality to an integer power; no decimal
                # evaluation of a root or near-equality enters this check.
                require(weighted_current_norm ** period
                        <= weighted_original_norm ** (period - 3 * twice_shift)
                        * reflected_weighted_original_norm ** (3 * twice_shift),
                        'exact multiplicative frozen-weight endpoint bound')
                require(weighted_current_norm <= (1 + 8 * weight) * weighted_original_norm,
                        'frozen reader condition-number interpolation')
                four_shifted = propagated(square_root, four_source, period, twice_shift)
                four_partner_shifted = propagated(square_root, four_source_partner, period, twice_shift)
                require(inner(four_shifted, four_shifted)
                        <= (1 - weight) * inner(four_original, four_original)
                        + weight * inner(four_partner_original, four_partner_original),
                        'four-reader complex source weighted endpoint bound')
                require(inner(four_shifted, four_shifted)
                        + inner(four_partner_shifted, four_partner_shifted)
                        <= inner(four_original, four_original)
                        + inner(four_partner_original, four_partner_original),
                        'full signed-conjugate four-reader completion contracts')
                for first, second in ((1, -sp.I), (2 + sp.I, 1 - 2 * sp.I)):
                    source = combine(electric, magnetic, first, second)
                    conjugate_source = combine(electric, magnetic,
                                               sp.conjugate(first), sp.conjugate(second))
                    expected = row_action(adjunction, conjugate_source)
                    for row in range(4):
                        require(source[row].H == expected[row],
                                'coherent adjoint conjugates both scalar coefficients')
                    source_original = propagated(square_root, source, period, 0)
                    conjugate_original = propagated(square_root, conjugate_source, period, 0)
                    source_shifted = propagated(square_root, source, period, twice_shift)
                    require(inner(source_shifted, source_shifted)
                            <= (1 - weight) * inner(source_original, source_original)
                            + weight * inner(conjugate_original, conjugate_original),
                            'explicit complex-source weighted endpoint bound')

            # Keep every ordered row and both noncommuting multiplier placements.
            for first_shift, second_shift in ((0, 1), (1, 3), (3, 3)):
                left = propagated(square_root, full_current, period, 2 * first_shift)
                right = propagated(square_root, full_current, period, 2 * second_shift)
                mixed = inner(left, right, multiplier)
                first_arc = period // 3 - 2
                second_arc = period - period // 3 - 2
                ordered = sp.expand(sum((
                    transfer ** (second_arc - first_shift - second_shift)
                    * row.H * square_root ** (first_arc + 2 * first_shift)
                    * multiplier * square_root ** (first_arc + 2 * second_shift)
                    * row).trace() for row in full_current))
                require(mixed == ordered, 'exact original-current mixed trace order')
                require(sp.expand(sp.conjugate(mixed) * mixed)
                        <= inner(left, left, multiplier) * inner(right, right, multiplier),
                        'positive-form Cauchy Schwarz including the complex mixed term')
                require(sp.expand(sp.conjugate(mixed) * mixed) <= original_norm ** 2,
                        'mixed form bounded in the original real-current denominator')

            positions = (0, 1, 3)
            coefficients = (1, -2, sp.I)
            columns = [propagated(square_root, full_current, period, 2 * shift)
                       for shift in positions]
            coherent = [sum((coefficients[index] * columns[index][row]
                             for index in range(3)), sp.zeros(4))
                        for row in range(4)]
            require(inner(coherent, coherent, multiplier) <= 16 * original_norm,
                    'complete coherent combination costs the squared coefficient one-norm')
            expanded = sp.expand(sum(sp.conjugate(coefficients[left]) * coefficients[right]
                                    * inner(columns[left], columns[right], multiplier)
                                    for left in range(3) for right in range(3)))
            require(inner(coherent, coherent, multiplier) == expanded,
                    'all nine coherent combination cross terms retained')

            # Complete physical strip identity represented algebraically. Its
            # original Wilson/cubic content is supplied by the immutable strip
            # theorem, not inferred from these finite source coefficients.
            difference = combine(electric, magnetic, -1, 1)
            supercurrent = row_action(gamma_zero, difference)
            derivative_mark = [(transfer ** 2 * row - row * transfer ** 2) / 2
                               for row in supercurrent]
            ward_mark = [-derivative_mark[row]
                         + transfer * full_current[row] * transfer / 2
                         for row in range(4)]
            center = period // 12
            separation = period // 3 + 2 * center
            ward_column = [square_root ** (separation - 4) * row
                           * square_root ** (period - separation - 4)
                           for row in ward_mark]
            derivative_column = [square_root ** (separation - 4) * row
                                 * square_root ** (period - separation - 4)
                                 for row in derivative_mark]
            current_column = propagated(square_root, full_current, period, 2 * center)
            future_column = propagated(square_root, supercurrent, period, 2 * (center + 1))
            past_column = propagated(square_root, supercurrent, period, 2 * (center - 1))
            for row in range(4):
                require(derivative_column[row] == (future_column[row] - past_column[row]) / 2,
                        'full Ward derivative keeps original future-minus-past padding')
                require(ward_column[row] == -future_column[row] / 2
                        + past_column[row] / 2 + current_column[row] / 2,
                        'all three complete Ward columns with exact coefficients')
            difference_original = propagated(square_root, difference, period, 0)
            difference_original_norm = inner(difference_original, difference_original)
            derivative_envelope = (sp.Rational(2, center ** 2 - 1)
                                   * sp.Rational(center - 1, center + 1) ** center)
            for halo_form_bound in (sp.Integer(1), sp.Rational(1, 1000)):
                scaled_multiplier = halo_form_bound * multiplier
                derivative_multiplier_norm = inner(derivative_column, derivative_column,
                                                    scaled_multiplier)
                require(derivative_multiplier_norm <= halo_form_bound * difference_original_norm,
                        'same-cut derivative combination has coefficient one-norm one')
                require(derivative_multiplier_norm <= derivative_envelope * difference_original_norm,
                        'complete derivative smoothing remains valid for a contractive multiplier')
                minimized = min(halo_form_bound, derivative_envelope)
                ward_multiplier_norm = inner(ward_column, ward_column, scaled_multiplier)
                remainder = (ward_multiplier_norm - minimized * difference_original_norm
                             - halo_form_bound * original_norm / 4)
                require(remainder <= 0 or remainder ** 2
                        <= minimized * difference_original_norm * halo_form_bound * original_norm,
                        'complete Ward halo bound with explicit unpaid source ratio and cross term')
                expanded_ward = (derivative_multiplier_norm
                                 + inner(current_column, current_column, scaled_multiplier) / 4
                                 - sp.re(inner(derivative_column, current_column, scaled_multiplier)))
                require(ward_multiplier_norm == expanded_ward,
                        'entire Ward cross term remains in the exact halo norm')

            for displacement in range(-center, center + 1):
                require(0 <= center + displacement <= sp.Rational(period, 6)
                        and 0 <= center - displacement <= sp.Rational(period, 6),
                        'entire stated inward collar remains in its admissible strip')
                require((period // 3 - 2) + center + displacement
                        + center - displacement + 2 == period // 3 + 2 * center,
                        'inward collar has separation t plus twice its center')
            require(-sp.Rational(period // 3 - 2, 2) < 0,
                    'reaching the original short reflection cut is outward')
            require(sp.Rational(period - period // 3 - 2, 2) > sp.Rational(period, 6),
                    'reaching the original long reflection cut exceeds the strip')
            certificates.append({'fixture': fixture, 'period': period,
                                 'entire_fock_dimension': 4, 'complete_spinor_rows': 4,
                                 'complex_form_and_mixed_bounds': 'PASS'})
    return certificates


def complex_noncontraction_diagnostic():
    annihilation = sp.Matrix([[0, 1], [0, 0]])
    electric = [annihilation, annihilation, -annihilation.H, annihilation.H]
    magnetic = [sp.I * annihilation, sp.I * annihilation,
                sp.I * annihilation.H, -sp.I * annihilation.H]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    adjunction = sp.BlockMatrix([[zero, epsilon], [-epsilon, zero]]).as_explicit()
    for source in (electric, magnetic):
        expected = row_action(adjunction, source)
        for row in range(4):
            require(source[row].H == expected[row], 'diagnostic retains every adjoint row')
            require(source[row] != sp.zeros(2), 'both diagnostic source families have all four nonzero rows')
    square_root = sp.diag(1, sp.Rational(1, 2))
    source = combine(electric, magnetic, 1, -sp.I)
    conjugate_source = combine(electric, magnetic, 1, sp.I)
    original = propagated(square_root, source, 36, 0)
    shifted = propagated(square_root, source, 36, 2)
    conjugate_original = propagated(square_root, conjugate_source, 36, 0)
    conjugate_shifted = propagated(square_root, conjugate_source, 36, 2)
    require(inner(shifted, shifted) == 16 * inner(original, original),
            'single complex source need not contract: exact ratio sixteen')
    require(inner(shifted, shifted) + inner(conjugate_shifted, conjugate_shifted)
            <= inner(original, original) + inner(conjugate_original, conjugate_original),
            'adjoint completion still contracts in the same diagnostic')
    original_gram = gram(square_root, electric, magnetic, 36, 0)
    require(sp.im(original_gram[0, 1]) != 0,
            'adjunction alone does not make the mixed source Gram real')
    return {'auxiliary_period': 36, 'full_fixture_dimension': 2,
            'complete_spinor_rows': 4, 'single_complex_norm_ratio': '16',
            'conjugate_completed_form': 'contractive',
            'scope': 'logical diagnostic only; not the physical Wilson current'}


def frozen_reader_noncontraction_diagnostic():
    annihilation = sp.Matrix([[0, 1], [0, 0]])
    source = [annihilation, -annihilation.H, annihilation, annihilation.H]
    gamma_zero = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                            [1, 0, 0, 0], [0, 1, 0, 0]])
    adjunction = sp.Matrix([[0, 0, 0, 1], [0, 0, -1, 0],
                            [0, -1, 0, 0], [1, 0, 0, 0]])
    expected = row_action(adjunction, source)
    for row in range(4):
        require(source[row].H == expected[row], 'frozen reader diagnostic complete real adjunction')
        require(source[row] != sp.zeros(2), 'frozen reader diagnostic retains all nonzero source rows')
    square_root = sp.diag(1, sp.Rational(1, 2))
    original = propagated(square_root, source, 36, 0)
    exchanged = propagated(square_root, source, 36, 12)
    reader_root = 2 * sp.eye(4) + gamma_zero
    reflected_root = 2 * sp.eye(4) - gamma_zero
    original_weighted = row_action(reader_root, original)
    exchanged_weighted = row_action(reader_root, exchanged)
    original_reflected = row_action(reflected_root, original)
    ratio = inner(exchanged_weighted, exchanged_weighted) / inner(original_weighted, original_weighted)
    require(ratio == sp.Rational(150994945, 16777225),
            'single positive frozen reader weight can increase under inward transport')
    require(ratio > 1 and ratio < 9, 'diagnostic lies strictly between one and its exact condition number')
    require(inner(exchanged_weighted, exchanged_weighted)
            == inner(original_reflected, original_reflected),
            'exchanged endpoint is precisely the reflected reader weight')
    return {'full_fixture_dimension': 2, 'complete_spinor_rows': 4,
            'frozen_weight': '5 I + 4 gamma_0',
            'exact_endpoint_ratio': str(ratio), 'condition_number': '9',
            'scope': 'logical frozen-weight diagnostic; no claim that this weight equals the physical Ward slopes'}


def exact_halo_arithmetic():
    radius, exponential = sp.symbols('radius exponential')
    count = 2 * (radius + 7) * (radius + 8) * (2 * radius + 15)
    require(sp.expand(count) == 4 * radius ** 3 + 90 * radius ** 2 + 674 * radius + 1680,
            'complete spatial halo counting polynomial')
    require(count.subs(radius, 0) == 1680, 'exact radius-six spatial count')
    require(8 * 120 ** 2 == 115200, 'exact bad-plaquette conversion factor')
    moments = [1 / (1 - exponential)]
    for order in range(1, 4):
        moments.append(sp.factor(exponential * sp.diff(moments[-1], exponential)))
    geometric = (1 - exponential) * (1680 * moments[0] + 674 * moments[1]
                                     + 90 * moments[2] + 4 * moments[3])
    displayed = (1680 + 674 * exponential / (1 - exponential)
                 + 90 * exponential * (1 + exponential) / (1 - exponential) ** 2
                 + 4 * exponential * (1 + 4 * exponential + exponential ** 2)
                 / (1 - exponential) ** 3)
    require(sp.factor(geometric - displayed) == 0,
            'exact complete geometric halo sum, including every polynomial coefficient')
    require(sp.Rational(16, 5) * 2640 + sp.Rational(39, 2) == sp.Rational(16935, 2),
            'constant term in the complete source-plane potential bound')
    require(sp.Rational(16, 5) * 80 + sp.Rational(9, 2) == sp.Rational(521, 2),
            'logarithmic coefficient in the complete source-plane potential bound')
    for period in range(36, 301, 3):
        require(sp.Rational(period - 4, period // 3 - 2) <= sp.Rational(16, 5),
                'finite arithmetic replay of unchanged energy coefficient')
        for twice_shift in (0, period // 3):
            require(min(period // 3 - 2 + twice_shift,
                        period - period // 3 - 2 - twice_shift) >= period // 3 - 2,
                    'both endpoint exponents retain the original minimum arc')


def audit_sources(cache):
    if cache is None:
        return {'performed': False, 'reason': '--source-cache was not supplied'}
    manifest = json.loads(Path(__file__).with_name('complex_mixed_temporal_source_manifest.json').read_text())
    checked = []
    for entry in manifest['sources']:
        path = cache / entry['cache_file']
        data = path.read_bytes()
        require(len(data) == entry['byte_count'], 'immutable source byte count: ' + entry['cache_file'])
        require(hashlib.sha256(data).hexdigest() == entry['sha256'],
                'immutable source SHA-256: ' + entry['cache_file'])
        require(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
                == entry['git_blob'], 'immutable Git blob: ' + entry['cache_file'])
        checked.append({'file': entry['cache_file'], 'git_blob': entry['git_blob'],
                        'byte_count': len(data)})
    return {'performed': True, 'sources': checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-cache', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    certificates = finite_full_source_checks()
    diagnostic = complex_noncontraction_diagnostic()
    frozen_reader_diagnostic = frozen_reader_noncontraction_diagnostic()
    exact_halo_arithmetic()
    source_audit = audit_sources(args.source_cache)
    receipt = {'status': 'PASS', 'assertions': ASSERTIONS,
               'arithmetic': 'exact integer, rational and Gaussian-rational matrices; symbolic rational identities',
               'scope': 'complex and four-reader completion, frozen positive reader weights, full mixed forms, complete Ward halo corollary, same-cut spatial constants and placement; no interacting Haar quadrature or score claim',
               'certificates': certificates,
               'complex_diagnostic': diagnostic,
               'frozen_reader_diagnostic': frozen_reader_diagnostic,
               'source_byte_audit': source_audit,
               'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    serialized = json.dumps(receipt, indent=2) + '\n'
    if args.output is not None:
        args.output.write_text(serialized)
    print(serialized, end='')


if __name__ == '__main__':
    main()
