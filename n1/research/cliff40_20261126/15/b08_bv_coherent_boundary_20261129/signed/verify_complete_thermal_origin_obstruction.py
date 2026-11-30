#!/usr/bin/env python3
"""Exact full 64-state thermal/CAR implication control; no Wilson center.

One primary method group. The entire four-spinor columns and both
thermal arcs are contracted. Two histories are independently summed.
Default execution is read-only and checks the complete frozen receipt.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from math import lcm
from pathlib import Path


HERE = Path(__file__).resolve().parent
INPUT = 'b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b'
TREE = '7938aede45f4573d44e70b93839ba2247a109e24'
GAMMA0 = (1, 1, -1, -1)
REFLECTION = ((3, 1), (2, -1), (1, -1), (0, 1))
DIMENSION = 64
IDENTITY = {(j, j): Fraction(1) for j in range(DIMENSION)}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(value):
    value = Fraction(value)
    return str(value.numerator) + '/' + str(value.denominator)


def clean(matrix):
    return {key: Fraction(value) for key, value in matrix.items() if value}


def scale(matrix, value):
    return clean({key: entry * value for key, entry in matrix.items()})


def add(left, right):
    result = dict(left)
    for key, value in right.items():
        result[key] = result.get(key, Fraction(0)) + value
    return clean(result)


def adjoint(matrix):
    # Every fixture entry is real rational. This is the full adjoint.
    return {(j, i): value for (i, j), value in matrix.items()}


def multiply(left, right):
    right_rows = {}
    for (i, j), value in right.items():
        right_rows.setdefault(i, []).append((j, value))
    result = {}
    for (i, k), value in left.items():
        for j, entry in right_rows.get(k, []):
            result[i, j] = result.get((i, j), Fraction(0)) + value * entry
    return clean(result)


def anticommutator(left, right):
    return add(multiply(left, right), multiply(right, left))


def source_pins():
    registry = json.loads((HERE / 'source_provenance.json').read_text())
    assert registry['input_commit'] == INPUT and registry['input_tree'] == TREE
    for row in registry['sources']:
        raw = (HERE / row['copy']).read_bytes()
        assert len(raw) == row['bytes']
        assert hashlib.sha256(raw).hexdigest() == row['sha256']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == row['git_blob']
        assert row['input_commit'] == INPUT
    assert len(registry['sources']) == 7
    return len(registry['sources'])


def canonical_operators():
    operators = []
    for mode in range(6):
        matrix = {}
        for state in range(DIMENSION):
            if state & (1 << mode):
                sign = -1 if (state & ((1 << mode) - 1)).bit_count() % 2 else 1
                matrix[state ^ (1 << mode), state] = Fraction(sign)
        operators.append(matrix)
    for left in range(6):
        for right in range(6):
            assert anticommutator(operators[left], operators[right]) == {}
            assert anticommutator(operators[left], adjoint(operators[right])) == (IDENTITY if left == right else {})
    return operators


def raw_column(operators, weights):
    annihilation = []
    for spin in range(2):
        row = {}
        for color in range(3):
            row = add(row, scale(operators[2 * color + spin], weights[color]))
        annihilation.append(row)
    # The original complete canonical column convention, with both
    # annihilation and creation orderings and their charge signs.
    return [annihilation[0], annihilation[1],
            scale(adjoint(annihilation[1]), -1), adjoint(annihilation[0])]


def mark(column, eigenvalues):
    return [{(i, j): value * eigenvalues[i] * eigenvalues[j]
             for (i, j), value in row.items()} for row in column]


def gamma(column):
    return [scale(row, GAMMA0[a]) for a, row in enumerate(column)]


def combine(left, right, factor=Fraction(1)):
    return [add(left[a], scale(right[a], factor)) for a in range(4)]


def coherent_adjoint(column, sign=1):
    return all(adjoint(column[a]) == scale(column[b], sign * multiplier)
               for a, (b, multiplier) in enumerate(REFLECTION))


def coefficients(N):
    t = N // 3
    assert N == 3 * t and N >= 36
    first = (Fraction(16, 9) * Fraction(2, 3)**t
             * (1 + Fraction(1, 2)**N) / (1 + Fraction(1, 3)**N)
             * (Fraction(1, 3)**t - Fraction(1, 5)**t)
             / (Fraction(1, 2)**t - Fraction(1, 5)**t))
    third = (Fraction(5, 9) * Fraction(5, 3)**t
             * (1 + Fraction(1, 5)**N) / (1 + Fraction(1, 3)**N)
             * (Fraction(1, 2)**t - Fraction(1, 3)**t)
             / (Fraction(1, 2)**t - Fraction(1, 5)**t))
    result = [first, Fraction(-1), third]
    assert 0 < first < Fraction(512, 729) < 1
    assert third > Fraction(390625, 118098) > 3
    assert len(set(result)) == 3
    assert all(value and 1 - value for value in result)
    assert sum(result) > 2
    forward = [(Fraction(r) - Fraction(1, r)) * Fraction(1, r)**t
               / (1 + Fraction(1, r)**N) for r in (2, 3, 5)]
    reverse = [forward[j] * Fraction(1, r)**(N - 2 * t)
               for j, r in enumerate((2, 3, 5))]
    assert all(value for value in forward + reverse)
    assert sum(result[j] * forward[j] for j in range(3)) == 0
    assert sum(result[j] * reverse[j] for j in range(3)) == 0
    return result


def complete_thermal_case(N, operators):
    t = N // 3
    electric_weights = coefficients(N)
    magnetic_weights = [1 - value for value in electric_weights]
    eigenvalues = [Fraction(1, 2)**((state & 3).bit_count())
                  * Fraction(1, 3)**(((state >> 2) & 3).bit_count())
                  * Fraction(1, 5)**(((state >> 4) & 3).bit_count())
                  for state in range(DIMENSION)]
    powers = [[value**power for power in range(N + 1)] for value in eigenvalues]
    partition = sum(row[N] for row in powers)
    assert partition == (1 + Fraction(1, 2)**N)**2 * (1 + Fraction(1, 3)**N)**2 * (1 + Fraction(1, 5)**N)**2
    full_raw = raw_column(operators, [Fraction(1)] * 3)
    electric_raw = raw_column(operators, electric_weights)
    magnetic_raw = raw_column(operators, magnetic_weights)
    full = mark(full_raw, eigenvalues)
    electric = mark(electric_raw, eigenvalues)
    magnetic = mark(magnetic_raw, eigenvalues)
    current = gamma(electric)
    supercurrent = combine(gamma(full), current, Fraction(-2))
    assert combine(electric, magnetic) == full
    assert all(coherent_adjoint(column) for column in (full, electric, magnetic))
    assert coherent_adjoint(current, -1) and coherent_adjoint(supercurrent, -1)
    for column in (full, electric, magnetic):
        assert len(column) == 4 and all(row for row in column)
        assert all(any(j == state for row in column for _, j in row) for state in range(DIMENSION))
        assert all(any((i, j) in row for row in column for i, j in op) for op in operators)

    mixed_contact = sum(electric_weights)
    for a in range(4):
        for b in range(4):
            assert anticommutator(adjoint(full_raw[a]), electric_raw[b]) == (scale(IDENTITY, mixed_contact) if a == b else {})
            for column, weights in ((electric_raw, electric_weights), (magnetic_raw, magnetic_weights)):
                assert anticommutator(adjoint(column[a]), column[b]) == (scale(IDENTITY, sum(value**2 for value in weights)) if a == b else {})

    def thermal_rows(left, right, separation, gamma_inserted=False):
        assert separation >= 2 and N - separation >= 2
        rows = [Fraction(0) for _ in range(DIMENSION)]
        for a in range(4):
            factor = GAMMA0[a] if gamma_inserted else 1
            for (i, j), value in left[a].items():
                rows[j] += (factor * value * right[a].get((i, j), Fraction(0))
                            * powers[j][N - separation - 2] * powers[i][separation - 2])
        return [value / (N**3 * partition) for value in rows]

    def thermal(left, right, separation, gamma_inserted=False):
        return sum(thermal_rows(left, right, separation, gamma_inserted))

    def difference_rows(left, right, gamma_inserted=False):
        plus = thermal_rows(left, right, t + 1, gamma_inserted)
        minus = thermal_rows(left, right, t - 1, gamma_inserted)
        return [(plus[j] - minus[j]) / 2 for j in range(DIMENSION)]

    def difference(left, right, gamma_inserted=False):
        return sum(difference_rows(left, right, gamma_inserted))

    c1_rows = thermal_rows(full, full, t, True)
    c2_rows = thermal_rows(full, full, t)
    tau1_rows = difference_rows(full, current, True)
    tau2_rows = difference_rows(full, current)
    s1_rows = difference_rows(full, supercurrent, True)
    s2_rows = difference_rows(full, supercurrent)
    c1, c2, tau1, tau2, s1, s2 = map(sum, (c1_rows, c2_rows, tau1_rows, tau2_rows, s1_rows, s2_rows))
    dc1, dc2 = difference(full, full, True), difference(full, full)
    assert tau1 == tau2 == 0
    assert s1 == dc2 - 2 * tau1 < 0
    assert s2 == dc1 - 2 * tau2 > 0
    assert c2 > abs(c1)
    for separation in (t - 1, t, t + 1):
        exact_c2 = sum(2 * (Fraction(1, r)**separation + Fraction(1, r)**(N - separation))
                       / (N**3 * (1 + Fraction(1, r)**N)) for r in (2, 3, 5))
        exact_c1 = sum(2 * (Fraction(1, r)**(N - separation) - Fraction(1, r)**separation)
                       / (N**3 * (1 + Fraction(1, r)**N)) for r in (2, 3, 5))
        assert thermal(full, full, separation) == exact_c2
        assert thermal(full, full, separation, True) == exact_c1
        for column, weights in ((electric, electric_weights), (magnetic, magnetic_weights)):
            exact_mixed = sum(2 * weights[j] * (Fraction(1, r)**separation + Fraction(1, r)**(N - separation))
                              / (N**3 * (1 + Fraction(1, r)**N)) for j, r in enumerate((2, 3, 5)))
            exact_mixed_gamma = sum(2 * weights[j] * (Fraction(1, r)**(N - separation) - Fraction(1, r)**separation)
                                    / (N**3 * (1 + Fraction(1, r)**N)) for j, r in enumerate((2, 3, 5)))
            assert thermal(full, column, separation) == exact_mixed
            assert thermal(full, column, separation, True) == exact_mixed_gamma

    gram_ee = -difference(electric, electric)
    gram_eb = -difference(electric, magnetic)
    gram_bb = -difference(magnetic, magnetic)
    gram_determinant = gram_ee * gram_bb - gram_eb**2
    assert gram_ee > 0 and gram_bb > 0 and gram_determinant > 0
    assert gram_eb == -gram_ee
    assert gram_bb == gram_ee - dc2
    assert gram_determinant == gram_ee * (-dc2)

    def wronskian(column):
        first = thermal(column, column, t, True)
        second = thermal(column, column, t)
        return first * difference(column, column, True) - second * difference(column, column)

    full_wronskian = c1 * dc1 - c2 * dc2
    exact_wronskian = sum(
        4 * (Fraction(v) - Fraction(1, v) - Fraction(u) + Fraction(1, u))
        * (Fraction(1, u)**(N - t) * Fraction(1, v)**t - Fraction(1, u)**t * Fraction(1, v)**(N - t))
        / (N**6 * (1 + Fraction(1, u)**N) * (1 + Fraction(1, v)**N))
        for u, v in ((2, 3), (2, 5), (3, 5)))
    assert full_wronskian == exact_wronskian > 0
    assert wronskian(electric) > 0 and wronskian(magnetic) > 0
    cancel_values = [-electric_weights[j] / magnetic_weights[j] for j in range(3)]
    assert len(set(cancel_values)) == 3
    for canceled, value in enumerate(cancel_values):
        weights = [electric_weights[j] + value * magnetic_weights[j] for j in range(3)]
        assert weights[canceled] == 0 and sum(bool(item) for item in weights) == 2
        entire_combination = combine(electric, magnetic, value)
        assert wronskian(entire_combination) > 0
        assert -difference(entire_combination, entire_combination) > 0

    # Contract the two independent complete history indices explicitly.
    # A common exact denominator makes this integer arithmetic, without
    # identifying either history or discarding its nonsummed electric row.
    denominator = lcm(*(value.denominator for row in
                        (c1_rows, c2_rows, tau1_rows, tau2_rows, s1_rows, s2_rows)
                        for value in row))
    integer_rows = [[value.numerator * (denominator // value.denominator) for value in row]
                    for row in (c1_rows, c2_rows, tau1_rows, tau2_rows, s1_rows, s2_rows)]
    c1i, c2i, tau1i, tau2i, s1i, s2i = integer_rows
    numerator = sum(s2i[i] * tau1i[j] - s1i[i] * tau2i[j]
                    for i in range(DIMENSION) for j in range(DIMENSION))
    determinant = sum(c1i[i] * tau2i[j] - c2i[i] * tau1i[j]
                      for i in range(DIMENSION) for j in range(DIMENSION))
    assert numerator == determinant == 0
    assert any(tau1i) and any(tau2i)
    assert c1 * (s2 * tau1 - s1 * tau2) + dc2 * (c1 * tau2 - c2 * tau1) == tau1 * full_wronskian
    assert c2 * (s2 * tau1 - s1 * tau2) + dc1 * (c1 * tau2 - c2 * tau1) == tau2 * full_wronskian

    return {
        'N': N, 't': t, 'complete_fock_states': DIMENSION,
        'canonical_modes': 6, 'complete_spinor_outputs': 4,
        'nonzero_color_coefficients_per_piece': 3,
        'electric_coefficients': [exact(value) for value in electric_weights],
        'magnetic_coefficients': [exact(value) for value in magnetic_weights],
        'whole_partition': exact(partition),
        'c1': exact(c1), 'c2': exact(c2),
        'centered_c1': exact(dc1), 'centered_c2': exact(dc2),
        'tau1': exact(tau1), 'tau2': exact(tau2),
        's1': exact(s1), 's2': exact(s2),
        'complete_current_wronskian': exact(full_wronskian),
        'derivative_gram_ee': exact(gram_ee),
        'derivative_gram_eb': exact(gram_eb),
        'derivative_gram_bb': exact(gram_bb),
        'derivative_gram_determinant': exact(gram_determinant),
        'positive_raw_mixed_contact_coefficient': exact(mixed_contact),
        'both_thermal_orientations_canceled_separately': True,
        'complete_folded_readouts_match_at_three_separations': True,
        'strict_self_wronskians_at_all_three_single_color_cancellation_points': True,
        'all_real_combinations_strictness': 'Analytic affine-coefficient argument; the finite checks include every one-color cancellation.',
        'independent_history_pairs_explicitly_contracted': DIMENSION**2,
        'ward_numerator': '0/1', 'mixed_determinant': '0/1',
        'individual_history_electric_rows_nonzero': True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Write the author receipt; default only verifies.')
    args = parser.parse_args()
    source_count = source_pins()
    operators = canonical_operators()
    # Exact scalar constants used in the all-period inequalities.
    assert Fraction(32, 9) * Fraction(2, 3)**4 == Fraction(512, 729) < 1
    assert Fraction(25, 162) * Fraction(5, 3)**6 == Fraction(390625, 118098) > 3
    cases = [complete_thermal_case(N, operators) for N in (36, 39)]
    receipt = {
        'status': 'passed', 'input_commit': INPUT, 'input_tree': TREE,
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'human_operator': 'Li Botao', 'date': '29 November 2026, America/New_York',
        'primary_scientific_method_groups': 1, 'source_inputs_checked': source_count,
        'primary_group': 'Complete six-mode/four-spinor CAR thermal origin obstruction and exact two-history contractions',
        'proof_sha256': digest(HERE / 'complete_thermal_origin_obstruction.md'),
        'verifier_sha256': digest(Path(__file__)),
        'provenance_sha256': digest(HERE / 'source_provenance.json'),
        'cases': cases,
        'physical_source_comparison_on_P_zero': 'Exact identity only; the concrete one-quarter Wronskian margin requires the unproved estimate (4).',
        'all_period_control_scope': 'Equations (12)-(21) prove the auxiliary construction for every original admitted period. It does not instantiate Wilson dynamics.',
        'full_canonical_anticommutator_pairs_checked': 36,
        'physical_original_haar_centers_evaluated': 0,
        'original_wilson_source_dictionary_assigned_to_control': False,
        'original_wilson_cubic_contacts_assigned_to_control': False,
        'physical_integrated_origin_exclusion_certified': False,
        'physical_numerator_endpoints_established': False,
        'physical_determinant_margin_certified': False,
        'original_admissible_small_ratio_family_certified': False,
        'physical_current_margin_certified': False,
        'new_completion_credit': 0, 'reviewed_score': '1011/25',
        'lean_verification_claimed': False,
    }
    serialized = json.dumps(receipt, indent=2, sort_keys=True) + '\n'
    target = HERE / 'complete_thermal_origin_obstruction_receipt.json'
    if args.write:
        target.write_text(serialized)
    else:
        assert target.read_text() == serialized, 'Frozen author receipt differs from exact replay.'
    print(serialized, end='')


if __name__ == '__main__':
    main()
