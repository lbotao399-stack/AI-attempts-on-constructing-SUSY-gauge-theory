#!/usr/bin/env python3
"""Exact checks for the shared signed block estimate.

The finite operator and polynomial fixtures test algebra and sewing.
They are not an evaluation of the original interacting Wilson integral.
Default execution is read-only and prints the complete frozen receipt.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent


def exact(expression):
    return sp.cancel(sp.expand(expression))


def equal(left, right, label):
    if isinstance(left, sp.MatrixBase):
        assert left.shape == right.shape, label
        for a, b in zip(left, right):
            assert exact(a-b) == 0, (label, a-b)
    else:
        assert exact(left-right) == 0, (label, left-right)


def clifford():
    zero = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero.row_join(sp.I*p).col_join((-sp.I*p).row_join(zero)) for p in pauli]
    reflection = -charge*gamma[0]
    conjugation = gamma[1]*gamma[3]
    equal(conjugation.det(), 1, 'full spinor conjugation determinant')
    equal(conjugation.T*charge*conjugation, charge, 'charge conjugation reality')
    equal(conjugation*gamma[0], gamma[0]*conjugation, 'gamma0 readout reality')
    for mu in range(4):
        equal(conjugation*gamma[mu].conjugate()*conjugation.inv(), gamma[mu],
              'all four Clifford reality identities')
    equal(reflection, reflection.T, 'reflection symmetry')
    equal(reflection**2, sp.eye(4), 'reflection square')
    equal(gamma[0]*reflection, charge, 'first readout dual sign')
    equal(reflection*gamma[0], -charge, 'second ordered product sign')
    return charge, gamma[0], reflection


def psd2(matrix, label):
    equal(matrix, matrix.T, label+' symmetry')
    assert matrix[0, 0] >= 0 and matrix[1, 1] >= 0, label
    assert exact(matrix.det()) >= 0, label


def coherent_check():
    charge, gamma0, reflection = clifford()
    transfer = sp.diag(1, 2, 3, 4)
    parity = sp.diag(1, -1, -1, 1)
    left, right = transfer**4, transfer**10
    short_arc, long_arc = transfer**8, transfer**20

    def odd_seed(index, kind):
        matrix = sp.zeros(4)
        for row, column in itertools.product(range(4), repeat=2):
            if parity[row, row] != parity[column, column]:
                if kind == 0:
                    matrix[row, column] = (index+1)*(row+2)+(column+1)**2
                elif kind == 1:
                    matrix[row, column] = (-1)**(index+row)*(2*index+row+3*column+1)
                else:
                    matrix[row, column] = (index+2)*(row+1)-(column+2)**2
        return matrix

    def spin(matrix, columns):
        return [sum((matrix[a, b]*columns[b] for b in range(4)), sp.zeros(4))
                for a in range(4)]

    def coherent_source(kind):
        seeds = [odd_seed(a, kind) for a in range(4)]
        partner = spin(reflection, [value.H for value in seeds])
        return [(seeds[a]+partner[a])/2 for a in range(4)]

    chi = coherent_source(0)
    electric = coherent_source(1)
    current_t = spin(gamma0, electric)
    current_s = spin(gamma0, [chi[a]-2*electric[a] for a in range(4)])
    chi_mark = [transfer*value*transfer for value in chi]
    current_s_mark = [(transfer**2*value-value*transfer**2)/2 for value in current_s]
    current_t_mark = [(transfer**2*value-value*transfer**2)/2 for value in current_t]
    changed_mark = [chi_mark[a]+sp.Rational(1, 101)*odd_seed(a, 2) for a in range(4)]
    assert all(value != sp.zeros(4) for value in chi)
    assert any(changed_mark[a].H != spin(reflection, changed_mark)[a] for a in range(4))
    for collection in [chi_mark, current_s_mark, current_t_mark, changed_mark]:
        for value in collection:
            equal(parity*value*parity, -value, 'complete odd operator parity')
    for collection in [chi_mark, current_s_mark, current_t_mark]:
        partner = spin(reflection, collection)
        for a in range(4):
            equal(collection[a].H, partner[a], 'original coherent source adjoint')

    def column(mark):
        return [left*value*right for value in mark]

    def dual(mark):
        return column(spin(reflection, [value.H for value in mark]))

    def inner(first, second):
        return exact(sum(sp.trace(a.H*b) for a, b in zip(first, second)))

    def raw_pair(sink, probe):
        covariance = sp.Matrix(4, 4, lambda a, b:
                               -sp.trace(long_arc*probe[b]*short_arc*sink[a])/36**3)
        return [exact(sp.trace(charge*covariance)),
                exact(sp.trace(charge*gamma0*covariance))]

    original_column = column(chi_mark)
    approximate_dual = dual(changed_mark)
    original_dual = dual(chi_mark)
    for a in range(4):
        equal(original_dual[a], original_column[a], 'exact dual equals original column')
    normalization = inner(original_column, original_column)
    assert normalization > 0
    original_readouts, approximate_readouts = {}, {}
    for name, mark in [('c', chi_mark), ('s', current_s_mark), ('tau', current_t_mark)]:
        direct = raw_pair(mark, chi_mark)
        finite = raw_pair(mark, changed_mark)
        original_readouts[name] = direct
        approximate_readouts[name] = finite
        target = column(mark)
        equal(inner(approximate_dual, target)/normalization,
              finite[1]/original_readouts['c'][1], 'second readout dual sewing')
        equal(inner(spin(gamma0, approximate_dual), target)/normalization,
              finite[0]/original_readouts['c'][1], 'first readout dual sewing')
    equal(normalization, 36**3*original_readouts['c'][1], 'same current and spatial normalization')

    reflected_mark = spin(reflection, [value.H for value in changed_mark])
    ll = raw_pair(reflected_mark, changed_mark)[1]
    l0 = raw_pair(chi_mark, changed_mark)[1]
    zero_l = raw_pair(reflected_mark, chi_mark)[1]
    zero_zero = raw_pair(chi_mark, chi_mark)[1]
    difference = [approximate_dual[a]-original_column[a] for a in range(4)]
    equal(inner(difference, difference)/normalization,
          (ll-l0-zero_l+zero_zero)/zero_zero,
          'full reflected two-block mixed difference')
    equal(l0, zero_l, 'real cross terms')
    unreflected = raw_pair(changed_mark, changed_mark)[1]
    assert exact(unreflected-ll) != 0
    swapped = sum(sp.trace(transfer**8*changed_mark[a]*transfer**20*changed_mark[a].H)
                  for a in range(4))
    correct = sum(sp.trace(transfer**20*changed_mark[a]*transfer**8*changed_mark[a].H)
                  for a in range(4))
    assert exact(swapped-correct) != 0

    kappa = approximate_readouts['c'][1]/original_readouts['c'][1]
    assert kappa > 0
    calibrated = [value/kappa for value in approximate_dual]
    calibrated_difference = [calibrated[a]-original_column[a] for a in range(4)]
    equal(inner(calibrated_difference, calibrated_difference)/normalization,
          (inner(difference, difference)/normalization-(kappa-1)**2)/kappa**2,
          'common current calibration')

    def antisymmetric(first, second):
        return [(sp.Integer(1), first, second), (-sp.Integer(1), second, first)]

    def tensor_inner(first, second):
        return exact(sum(a*b*inner(x, z)*inner(y, w)
                         for a, x, y in first for b, z, w in second))

    target_s, target_t = column(current_s_mark), column(current_t_mark)
    exact_probe_tensor = antisymmetric(original_column, spin(gamma0, original_column))
    finite_probe_tensor = antisymmetric(calibrated, spin(gamma0, calibrated))
    tensor_error = finite_probe_tensor+[(-a, x, y) for a, x, y in exact_probe_tensor]
    target_p = antisymmetric(target_s, target_t)
    target_delta = [(-a, x, y) for a, x, y in antisymmetric(original_column, target_t)]

    def ratios(readouts):
        c, current, tau = readouts['c'], readouts['s'], readouts['tau']
        return sp.Matrix([(current[1]*tau[0]-current[0]*tau[1])/c[1]**2,
                          (c[0]*tau[1]-c[1]*tau[0])/c[1]**2]).applyfunc(exact)

    exact_values, finite_values = ratios(original_readouts), ratios(approximate_readouts)
    direct_errors = finite_values-exact_values
    tensor_errors = sp.Matrix([tensor_inner(tensor_error, target)/(2*normalization**2)
                               for target in [target_p, target_delta]])
    equal(direct_errors, tensor_errors, 'same tensor gives both signed errors')
    gram = sp.Matrix(2, 2, lambda i, j:
                     tensor_inner([target_p, target_delta][i], [target_p, target_delta][j])
                     /(2*normalization**2)).applyfunc(exact)
    psd2(gram, 'complete signed target Gram')
    tensor_error_norm = tensor_inner(tensor_error, tensor_error)/(2*normalization**2)
    psd2((tensor_error_norm*gram-direct_errors*direct_errors.T).applyfunc(exact),
         'joint correlated error Cauchy bound')

    # Reverse the auxiliary electric source while retaining chi=E+B exactly.
    # Both target tensors reverse; their complete Gram matrix does not.
    reversed_t = [-value for value in current_t]
    reversed_s = spin(gamma0, [chi[a]+2*electric[a] for a in range(4)])
    reversed_t_mark = [(transfer**2*value-value*transfer**2)/2 for value in reversed_t]
    reversed_s_mark = [(transfer**2*value-value*transfer**2)/2 for value in reversed_s]
    reversed_target_p = antisymmetric(column(reversed_s_mark), column(reversed_t_mark))
    reversed_target_delta = [(-a, x, y) for a, x, y in
                            antisymmetric(original_column, column(reversed_t_mark))]
    for first, second in [(target_p, reversed_target_p),
                          (target_delta, reversed_target_delta)]:
        combined = first+second
        equal(tensor_inner(combined, combined), 0, 'same Gram cannot orient targets')
    assert exact_values[0] != 0 and exact_values[1] != 0

    # The normalization of the antisymmetric tensor is checked independently.
    base = sp.Matrix([1, 0])
    error = sp.Matrix([0, sp.Rational(1, 7)])
    grading = sp.diag(1, -1)
    raw = sp.kronecker_product(base+error, grading*(base+error))
    raw -= sp.kronecker_product(grading*(base+error), base+error)
    raw -= sp.kronecker_product(base, grading*base)-sp.kronecker_product(grading*base, base)
    raw_norm_square = (raw.T*raw)[0]
    equal(raw_norm_square, sp.Rational(8, 49), 'raw tensor sqrt2 factor')
    assert raw_norm_square > (sp.Rational(2, 7)+sp.Rational(1, 49))**2
    assert raw_norm_square/2 <= (sp.Rational(2, 7)+sp.Rational(1, 49))**2
    return {
        'four_spinor_outputs': 4, 'complete_auxiliary_Hilbert_dimension': 4,
        'thermal_period_used_in_arcs': 36, 'unmarked_arcs': [8, 20],
        'both_original_readouts': True,
        'approximate_mark_assumed_self_dual': False,
        'reflected_second_difference_exact': True,
        'wrong_unreflected_mark_detected': True, 'wrong_swapped_arcs_detected': True,
        'same_tensor_both_signed_errors': True,
        'signed_target_Gram_unchanged_under_both_target_reversal': True,
        'missing_sqrt2_for_raw_tensor_detected': True,
        'scope': 'Exact complete finite operator algebra; not a Wilson physical center.'}


def pfaffian(matrix):
    if matrix.rows == 0:
        return sp.Integer(1)
    result = 0
    for index in range(1, matrix.rows):
        retained = [i for i in range(matrix.rows) if i not in [0, index]]
        result += (-1)**(index+1)*matrix[0, index]*pfaffian(matrix.extract(retained, retained))
    return sp.expand(result)


def mixed_polynomial_check():
    first, second = sp.symbols('first second', real=True)
    original = sp.zeros(8)
    for i in range(8):
        for j in range(i+1, 8):
            original[i, j] = sp.Rational((i+1)*(j+2) % 7-3, 20)
            original[j, i] = -original[i, j]
    changes = [sp.zeros(8), sp.zeros(8)]
    for which, support in enumerate([range(4), range(4, 8)]):
        for i in support:
            for j in support:
                if i < j:
                    changes[which][i, j] = sp.Rational((i+j+which) % 5+1, 40)
                    changes[which][j, i] = -changes[which][i, j]
    for matrix in [original, *changes]:
        equal(matrix.T, -matrix, 'complete skew polynomial data')
    assert set(i for i in range(8) if any(changes[0][i, j] for j in range(8))).isdisjoint(
        set(i for i in range(8) if any(changes[1][i, j] for j in range(8))))
    full = original+first*changes[0]+second*changes[1]
    selected = [0, 7]
    remaining = [i for i in range(8) if i not in selected]
    # Complete two-source complementary Pfaffian, with its fixed orientation.
    polynomial = -pfaffian(full.extract(remaining, remaining))
    density = sp.expand((1+first/sp.Integer(13))*(1-second/sp.Integer(17))*polynomial)
    mixed = sp.expand(density-density.subs(second, 0)-density.subs(first, 0)
                      +density.subs({first: 0, second: 0}))
    assert mixed != 0
    assert all(a >= 1 and b >= 1 for (a, b), value in sp.Poly(mixed, first, second).terms())
    integrated_mixed_derivative = sp.integrate(sp.integrate(sp.diff(density, first, second),
                                                           (first, 0, 1)), (second, 0, 1))
    equal(mixed.subs({first: 1, second: 1}), integrated_mixed_derivative,
          'mixed second difference equals complete double derivative')
    step = sp.symbols('step', real=True)
    common_depth_difference = sp.expand(mixed.subs({first: step, second: step}))
    assert sp.Poly(common_depth_difference, step).coeff_monomial(step) == 0
    assert sp.Poly(common_depth_difference, step).coeff_monomial(step**2) != 0

    # A vacuum kernel is allowed: the source minor remains a polynomial.
    singular = sp.diag(sp.zeros(2), sp.Matrix([[0, 1], [-1, 0]]),
                       sp.Matrix([[0, 2], [-2, 0]]), sp.Matrix([[0, 3], [-3, 0]]))
    equal(pfaffian(singular), 0, 'vacuum Pfaffian kernel')
    assert pfaffian(singular[2:, 2:]) == 6
    return {'retained_matrix_size': 8, 'two_disjoint_schur_changes': True,
            'complete_mixed_difference': str(mixed),
            'all_terms_have_both_error_factors': True,
            'first_order_common_depth_term': '0',
            'surviving_kernel_source_minor': '6',
            'physical_inverse_used': False}


def shared_signed_functional_check():
    weights = [sp.Integer(2), -sp.Integer(1)]
    values = {'c1': [0, 1], 'c2': [1, 1], 's1': [1, 2], 's2': [3, -1],
              'tau1': [2, 1], 'tau2': [1, -2]}

    def evaluate(factors):
        result = {name: sum(weights[i]*factors[i]*row[i] for i in range(2))
                  for name, row in values.items()}
        result['P'] = result['s2']*result['tau1']-result['s1']*result['tau2']
        result['delta'] = result['c1']*result['tau2']-result['c2']*result['tau1']
        return result

    original = evaluate([1, 1])
    constant = evaluate([sp.Rational(7, 3)]*2)
    variable = evaluate([sp.Rational(11, 10), sp.Rational(9, 10)])
    for name in ['P', 'delta']:
        equal(original[name]/original['c2']**2, constant[name]/constant['c2']**2,
              'one common scalar cancels exactly')
        assert exact(original[name]/original['c2']**2-variable[name]/variable['c2']**2) != 0
    independent_P = sum(weights[i]*weights[j]
                        *(values['s2'][i]*values['tau1'][j]
                          -values['s1'][i]*values['tau2'][j])
                        for i, j in itertools.product(range(2), repeat=2))
    same_history_P = sum(weights[i]*(values['s2'][i]*values['tau1'][i]
                                    -values['s1'][i]*values['tau2'][i]) for i in range(2))
    equal(independent_P, original['P'], 'two independent histories')
    assert same_history_P != original['P']
    mass = sp.Rational(1, 2592)
    for data in [original, constant, variable]:
        b1 = -data['s1']-mass*data['c1']
        b2 = -data['s2']-mass*data['c2']
        equal(data['P']-mass*data['delta'], b1*data['tau2']-b2*data['tau1'],
              'same bare mass cancels in the shared Ward response')
        magnetic1, magnetic2 = data['s1']+data['tau1'], data['s2']+data['tau2']
        equal(data['P'], magnetic2*data['tau1']-magnetic1*data['tau2'],
              'electric electric terms cancel before a bound')
    return {'conditional_weights': [str(value) for value in weights],
            'two_history_P': str(independent_P), 'incorrect_same_history_P': str(same_history_P),
            'constant_common_factor_cancels': True,
            'field_dependent_factor_does_not_cancel': True,
            'mass_and_electric_electric_cancellations_exact': True,
            'scope': 'Signed algebra fixture only; no physical endpoint evidence.'}


def constants_and_support_check():
    bound = sp.Rational(5625, 36**2)+sp.Rational(540, 36)+sp.Rational(2916, 25)
    assert bound < 144
    equal(sp.Rational(3**2*9*6**2*4, 100), sp.Rational(2916, 25), 'two retained derivative coefficient')
    equal(sp.Rational(2*75*3*6*2, 10), 540, 'both scalar matrix mixed terms')
    equal(sp.Rational(24, 768), sp.Rational(1, 32), 'calibrated column constant')
    equal(sp.Rational(2, 32)+sp.Rational(1, 32**2), sp.Rational(65, 1024),
          'normalized antisymmetric tensor constant')
    assert 2*65**2 < 128**2
    records = []
    for period in [36, 39, 42, 96]:
        cut = period//3
        first, second = {0, 2}, {cut-2, cut}
        assert first.isdisjoint(second)
        assert 1 != cut-1 and 1 not in first | second and cut-1 not in first | second
        assert cut-4 >= 8 and period-cut-4 >= 20
        assert (cut-4)+(period-cut-4)+8 == period
        records.append({'N': period, 't': cut, 'fine_slices': [1, cut-1],
                        'boundary_sets': [sorted(first), sorted(second)],
                        'unmarked_arcs': [cut-4, period-cut-4]})
    return {'mixed_coefficient_at_minimum_N': str(bound), 'strict_upper_coefficient': 144,
            'calibrated_column_constant': '1/32',
            'normalized_tensor_constant': '65/1024',
            'joint_Euclidean_bound_constant': '1/8',
            'both_summed_norm_rows_before_normalization': '576*N^3',
            'original_norm_denominator': 'N^3*hat_c2',
            'support_checks': records}


def provenance_check():
    records = json.loads((ROOT/'source_provenance.json').read_text())
    for record in records['inputs']:
        data = (ROOT/'inputs'/record['filename']).read_bytes()
        git_blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        assert git_blob == record['git_blob']
        assert hashlib.sha256(data).hexdigest() == record['sha256']
    return {'passed': True, 'input_count': len(records['inputs'])}


def main():
    provenance = provenance_check()
    clifford()
    groups = {
        'complete_Clifford_reality_and_two_readout_signs': {'passed': True},
        'non_self_dual_mark_sewing_and_joint_tensor': coherent_check(),
        'full_mixed_Pfaffian_second_difference': mixed_polynomial_check(),
        'common_probe_signed_two_history_cancellations': shared_signed_functional_check(),
        'exact_constants_and_original_reflected_support': constants_and_support_check(),
    }
    result = {
        'scientific_method_groups': len(groups), 'provenance_groups': 1,
        'groups': groups, 'provenance': provenance, 'status': 'passed',
        'original_N36_gauge_integral_evaluated': False,
        'signed_physical_center_evaluated': False,
        'physical_determinant_exclusion': False,
        'admissible_tuned_family_constructed': False,
        'new_completion_credit': '0',
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
