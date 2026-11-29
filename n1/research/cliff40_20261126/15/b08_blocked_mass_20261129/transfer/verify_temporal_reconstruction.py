#!/usr/bin/env python3
"""Exact method checks; no Wilson integral or physical tuning is evaluated.

Replay: python3 -I -B verify_temporal_reconstruction.py
The default operation is read-only and prints deterministic JSON.
"""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent


def plus(*matrices):
    result = defaultdict(Fraction)
    for matrix in matrices:
        for position, value in matrix.items():
            result[position] += value
    return {position: value for position, value in result.items() if value}


def times(matrix, scalar):
    return {position: value * scalar for position, value in matrix.items() if value * scalar}


def adjoint(matrix):
    # Every auxiliary coefficient is real and exact.
    return {(column, row): value for (row, column), value in matrix.items()}


def product(left, right):
    rows = defaultdict(list)
    for (row, column), value in right.items():
        rows[row].append((column, value))
    result = defaultdict(Fraction)
    for (row, middle), value in left.items():
        for column, other in rows[middle]:
            result[row, column] += value * other
    return {position: value for position, value in result.items() if value}


def annihilator(mode):
    result = {}
    for state in range(64):
        if state & (1 << mode):
            target = state ^ (1 << mode)
            sign = -1 if (state & ((1 << mode) - 1)).bit_count() % 2 else 1
            result[target, state] = Fraction(sign)
    return result


def tensor(auxiliary, fermion):
    return {
        (64 * row + first, 64 * column + second): value * coefficient
        for (row, column), value in auxiliary.items()
        for (first, second), coefficient in fermion.items()
        if value * coefficient
    }


def hyperbolic_ratio(ratio, steps):
    if ratio == 1:
        return Fraction(1, steps)
    return (ratio - 1 / ratio) / (ratio**steps - ratio**(-steps))


def hyperbolic_sine(ratio, steps):
    return (ratio**steps - ratio**(-steps)) / 2


def mark(source, eigenvalues):
    return {
        (row, column): eigenvalues[row] * value * eigenvalues[column]
        for (row, column), value in source.items()
    }


def padding(source, eigenvalues, steps):
    return {
        (row, column): eigenvalues[row]**steps * value * eigenvalues[column]**steps
        for (row, column), value in source.items()
    }


def centered_mark(source, eigenvalues, steps):
    return {
        (row, column): (eigenvalues[row]**(2 * steps) - eigenvalues[column]**(2 * steps)) * value / 2
        for (row, column), value in source.items()
        if eigenvalues[row] != eigenvalues[column]
    }


def filtered(source, eigenvalues, steps=3, transfer_power=1):
    return {
        (row, column): value * hyperbolic_ratio((eigenvalues[row] / eigenvalues[column])**transfer_power, steps)
        for (row, column), value in source.items()
    }


def pairing(left, right, eigenvalues, period, separation, width):
    assert separation >= width and period - separation >= width
    return sum(
        (
            eigenvalues[row]**(separation - width)
            * eigenvalues[column]**(period - separation - width)
            * value * right.get((row, column), 0)
            for (row, column), value in left.items()
        ), Fraction(0)
    )


def column_pair(left, right, eigenvalues, period, separation, width):
    return sum(
        (pairing(a, b, eigenvalues, period, separation, width) for a, b in zip(left, right)),
        Fraction(0),
    )


def pin_audit():
    registry = json.loads((ROOT / 'source_registry.json').read_text())
    verified = []
    for source in registry['sources']:
        data = (ROOT / source['local_path']).read_bytes()
        blob = sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        assert len(data) == source['bytes']
        assert blob == source['git_blob']
        assert sha256(data).hexdigest() == source['sha256']
        verified.append({'path': source['local_path'], 'git_blob': blob})
    return {'input_commit': registry['input_commit'], 'input_tree': registry['input_tree'], 'verified': verified}


def symbolic_multiplier_group():
    ratio = sp.symbols('ratio', positive=True)
    value = (ratio - 1 / ratio) / (ratio**3 - ratio**(-3))
    assert sp.factor(value - 1 / (ratio**2 + 1 + ratio**(-2))) == 0
    assert sp.factor(value * (ratio**3 - ratio**(-3)) / 2 - (ratio - 1 / ratio) / 2) == 0
    assert sp.factor(value * value.subs(ratio, ratio**3)
                     - (ratio - 1 / ratio) / (ratio**9 - ratio**(-9))) == 0
    sine_squared = ((ratio - 1 / ratio) / 2)**2
    assert sp.factor(sp.Rational(1, 3) - value - 4 * sine_squared / (3 * (3 + 4 * sine_squared))) == 0
    # Independent exact residue sum, followed by the contour-period factor.
    energy = sp.symbols('energy', positive=True)
    residues = (
        sp.exp(-2 * energy) / sp.sinh(2 * sp.pi * sp.I / 3)
        + sp.exp(-4 * energy) / sp.sinh(4 * sp.pi * sp.I / 3)
    )
    assert sp.simplify(2 * sp.pi * sp.I * residues
                       - 4 * sp.pi / sp.sqrt(3) * (sp.exp(-2 * energy) - sp.exp(-4 * energy))) == 0
    contour_value = (sp.exp(-2 * energy) - sp.exp(-4 * energy)) / (1 - sp.exp(-6 * energy))
    assert sp.factor(contour_value.subs(sp.exp(energy), ratio) - value) == 0
    total_mass = sp.sqrt(3) / (4 * sp.pi) * 8 / sp.sqrt(3) * sp.atan(1 / sp.sqrt(3))
    assert sp.simplify(total_mass - sp.Rational(1, 3)) == 0
    for fraction in (Fraction(1), Fraction(2), Fraction(4), Fraction(1, 2), Fraction(3, 2), Fraction(2, 3)):
        assert 0 < hyperbolic_ratio(fraction, 3) <= Fraction(1, 3)
        assert hyperbolic_ratio(fraction, 3) * hyperbolic_ratio(fraction**3, 3) == hyperbolic_ratio(fraction, 9)
    return {'name': 'exact_multiplier_residue_mass_and_composition', 'passed': True}


def coherent_source_group():
    annihilators = [annihilator(mode) for mode in range(6)]
    identity = {(state, state): Fraction(1) for state in range(64)}
    for first in range(6):
        for second in range(6):
            assert plus(product(annihilators[first], adjoint(annihilators[second])),
                        product(adjoint(annihilators[second]), annihilators[first])) == (identity if first == second else {})
            assert plus(product(annihilators[first], annihilators[second]),
                        product(annihilators[second], annihilators[first])) == {}
    first = plus(*(annihilators[2 * color] for color in range(3)))
    second = plus(*(annihilators[2 * color + 1] for color in range(3)))
    sources = [first, second, adjoint(second), times(adjoint(first), -1)]
    assert adjoint(sources[0]) == times(sources[3], -1)
    assert adjoint(sources[1]) == sources[2]
    assert adjoint(sources[2]) == sources[1]
    assert adjoint(sources[3]) == times(sources[0], -1)
    for source in sources:
        assert source
        assert all((row.bit_count() - column.bit_count()) % 2 for row, column in source)
    square_trace = sum((sum((value * value for value in source.values()), Fraction(0)) for source in sources), Fraction(0))
    assert square_trace == 384
    return sources, {'name': 'complete_six_mode_canonical_and_four_output_adjoint', 'fock_dimension': 64,
                     'canonical_modes': 6, 'output_spinor_positions': 4,
                     'complete_source_square_trace': str(square_trace), 'passed': True}


def complete_model(sources):
    auxiliary = {
        (0, 0): Fraction(1), (1, 1): Fraction(2), (2, 2): Fraction(3),
        (0, 1): Fraction(1), (1, 0): Fraction(1),
        (0, 2): Fraction(1), (2, 0): Fraction(1),
    }
    eigenvalues = [value for value in (Fraction(1), Fraction(1, 2), Fraction(1, 4)) for _ in range(64)]
    columns = [mark(tensor(auxiliary, source), eigenvalues) for source in sources]
    return eigenvalues, columns


def same_cut_group(eigenvalues, columns):
    results = []
    fine = [centered_mark(column, eigenvalues, 1) for column in columns]
    coarse = [centered_mark(column, eigenvalues, 3) for column in columns]
    fine_padded = [padding(column, eigenvalues, 2) for column in fine]
    coarse_reconstructed = [filtered(column, eigenvalues) for column in coarse]
    assert fine_padded == coarse_reconstructed
    smeared = [filtered(column, eigenvalues) for column in columns]
    for period in (36, 39, 42):
        separation = period // 3
        norm = column_pair(columns, columns, eigenvalues, period, separation, 2)
        fine_norm = column_pair(fine, fine, eigenvalues, period, separation, 4)
        coarse_norm = column_pair(coarse, coarse, eigenvalues, period, separation, 8)
        assert fine_norm == column_pair(fine_padded, fine_padded, eigenvalues, period, separation, 8)
        assert 0 < fine_norm < coarse_norm / 9
        self_pair = column_pair(columns, smeared, eigenvalues, period, separation, 2)
        assert 0 < self_pair < norm / 3
        assert self_pair * (3 * norm + 4 * fine_norm) >= norm * norm
        assert norm / 3 - self_pair <= 4 * fine_norm / 9
        neighbors = (
            column_pair(columns, columns, eigenvalues, period, separation - 2, 2)
            + column_pair(columns, columns, eigenvalues, period, separation + 2, 2)
        )
        coarse_neighbors = (
            column_pair(columns, columns, eigenvalues, period, separation - 6, 2)
            + column_pair(columns, columns, eigenvalues, period, separation + 6, 2)
        )
        assert fine_norm == (neighbors - 2 * norm) / 4
        assert coarse_norm == (coarse_neighbors - 2 * norm) / 4
        for width in (2, 4, 8):
            for arc in (separation - width, period - separation - width):
                assert arc >= 0
                for value in eigenvalues:
                    assert value**arc == (value**3)**(arc // 3) * value**(arc % 3)
        partition = sum((value**period for value in eigenvalues), Fraction(0))
        assert partition == 64 * (1 + Fraction(1, 2)**period + Fraction(1, 4)**period)
        c2 = norm / (period**3 * partition)
        assert period**3 * partition * c2 == norm
        results.append({'N': period, 't': separation, 't_mod_3': separation % 3,
                        'full_auxiliary_dimension': len(eigenvalues),
                        'both_thermal_arcs_and_zero_energy_terms_retained': True,
                        'exact_fine_three_step_reconstruction': True,
                        'same_signal_jensen_and_deficit_bounds': True})
    return {'name': 'complete_same_cut_norm_and_all_residue_positions', 'periods': results, 'passed': True}


def nine_step_group(eigenvalues, columns):
    twice = [filtered(filtered(column, eigenvalues, transfer_power=3), eigenvalues) for column in columns]
    direct = [filtered(column, eigenvalues, steps=9) for column in columns]
    assert twice == direct
    period, separation = 60, 20
    nine = [centered_mark(column, eigenvalues, 9) for column in columns]
    fine = [centered_mark(column, eigenvalues, 1) for column in columns]
    nine_reconstructed = [filtered(column, eigenvalues, steps=9) for column in nine]
    fine_padded = [padding(column, eigenvalues, 8) for column in fine]
    assert nine_reconstructed == fine_padded
    assert column_pair(nine_reconstructed, nine_reconstructed, eigenvalues, period, separation, 20) == column_pair(fine, fine, eigenvalues, period, separation, 4)
    assert 36 // 3 < 20
    return {'name': 'complete_three_to_nine_composition_with_support_domain', 'N': period, 't': separation,
            'nine_step_width': 20, 'nine_step_current_not_asserted_at_N36': True, 'passed': True}


def mixed_sign_group(sources, eigenvalues, columns):
    period, separation = 36, 12
    comparison = {}
    for state, value, target in ((1, Fraction(1, 2), Fraction(1)), (2, Fraction(1, 4), Fraction(-2))):
        full_two_image_coefficient = 384 * (value**(period - separation) - value**separation) * hyperbolic_sine(1 / value, 3)
        comparison[0, state] = target / full_two_image_coefficient
        comparison[state, 0] = comparison[0, state]
    comparison_columns = [mark(tensor(comparison, source), eigenvalues) for source in sources]
    fine = [centered_mark(column, eigenvalues, 1) for column in columns]
    coarse = [centered_mark(column, eigenvalues, 3) for column in columns]
    comparison_four = [padding(column, eigenvalues, 1) for column in comparison_columns]
    comparison_eight = [padding(column, eigenvalues, 3) for column in comparison_columns]
    coarse_pair = column_pair(comparison_eight, coarse, eigenvalues, period, separation, 8)
    fine_pair = column_pair(comparison_four, fine, eigenvalues, period, separation, 4)
    reconstructed_pair = column_pair(comparison_eight, [filtered(column, eigenvalues) for column in coarse], eigenvalues, period, separation, 8)
    moved_filter_pair = column_pair([filtered(column, eigenvalues) for column in comparison_eight], coarse, eigenvalues, period, separation, 8)
    assert coarse_pair == -1
    assert fine_pair == reconstructed_pair == moved_filter_pair == Fraction(20, 273)
    assert hyperbolic_ratio(Fraction(2), 3) == Fraction(4, 21)
    assert hyperbolic_ratio(Fraction(4), 3) == Fraction(16, 273)
    return {'name': 'complete_mixed_pair_sign_does_not_transfer_unfiltered', 'N': period, 't': separation,
            'full_auxiliary_dimension': len(eigenvalues), 'coarse_pair': str(coarse_pair),
            'reconstructed_original_fine_pair': str(fine_pair),
            'method_check_only_not_a_Wilson_endpoint': True, 'passed': True}


def parameter_dependence_group():
    parameter = sp.symbols('parameter', real=True)
    ratio = 2 / (1 + parameter)
    fine = (ratio - 1 / ratio) / 2
    coarse = (ratio**3 - ratio**(-3)) / 2
    multiplier = 1 / (ratio**2 + 1 + ratio**(-2))
    assert sp.factor(fine - multiplier * coarse) == 0
    exact_derivative = sp.diff(fine, parameter).subs(parameter, 0)
    all_terms = sp.diff(multiplier * coarse, parameter).subs(parameter, 0)
    frozen_filter = multiplier.subs(parameter, 0) * sp.diff(coarse, parameter).subs(parameter, 0)
    missing = sp.diff(multiplier, parameter).subs(parameter, 0) * coarse.subs(parameter, 0)
    assert exact_derivative == all_terms == -sp.Rational(5, 4)
    assert frozen_filter == -sp.Rational(65, 28)
    assert missing == exact_derivative - frozen_filter == sp.Rational(15, 14)
    return {'name': 'parameter_dependent_filter_cannot_be_frozen', 'exact_derivative': str(exact_derivative),
            'incorrect_frozen_filter_derivative': str(frozen_filter), 'omitted_term': str(missing),
            'no_physical_modular_derivative_bound_asserted': True, 'passed': True}


def main():
    provenance = pin_audit()
    groups = [symbolic_multiplier_group()]
    sources, source_check = coherent_source_group()
    groups.append(source_check)
    eigenvalues, columns = complete_model(sources)
    groups.append(same_cut_group(eigenvalues, columns))
    groups.append(nine_step_group(eigenvalues, columns))
    groups.append(mixed_sign_group(sources, eigenvalues, columns))
    groups.append(parameter_dependence_group())
    report = {
        'status': 'passed', 'arithmetic': 'exact symbolic and rational',
        'scientific_method_groups': len(groups), 'groups': groups,
        'source_audit_separate_from_scientific_groups': provenance,
        'original_Wilson_N36_integral_evaluated': False,
        'admissible_tuned_mass_or_trajectory_proved': False,
        'physical_endpoint_or_determinant_exclusion_proved': False,
        'completion_credit_claimed': '0',
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
