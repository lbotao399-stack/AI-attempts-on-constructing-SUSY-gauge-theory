#!/usr/bin/env python3
"""Exact method checks for the fine-pair theorem, not physical gauge quadrature.

Three independently expressed computations are compared: pair elimination,
complementary Pfaffian expansion, and direct finite Grassmann coefficients.
The Wilson fixture retains the complete four-spinor/three-color block and
noncommuting spatial adjoint links. The retained-kernel fixture is algebraic.
No original period-36 integral, tuned mass, or acceptance increment is claimed.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
ASSERTIONS = 0


def require(value):
    global ASSERTIONS
    ASSERTIONS += 1
    assert bool(value)


def reduce(value):
    return sp.cancel(sp.expand_complex(value))


def matrix_reduce(matrix):
    return matrix.applyfunc(reduce)


def equal(first, second):
    if isinstance(first, sp.MatrixBase):
        require(first.shape == second.shape)
        require(all(reduce(x) == 0 for x in first-second))
    else:
        require(reduce(first-second) == 0)


def exact_text(value):
    return str(sp.factor(value))


def charge_blocks(number):
    return sp.diag(*[sp.Matrix([[0, 1], [-1, 0]]) for _ in range(number)])


def clifford():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    epsilon = charge_blocks(1)
    zero = sp.zeros(2)
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero.row_join(sp.I*p).col_join((-sp.I*p).row_join(zero)) for p in pauli]
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    for first, second in itertools.product(range(4), repeat=2):
        equal(gamma[first]*gamma[second]+gamma[second]*gamma[first],
              2*sp.eye(4) if first == second else sp.zeros(4))
    for item in gamma:
        equal(item.H, item)
        equal(item.T*charge, -charge*item)
    equal(charge.H*charge, sp.eye(4))
    equal(charge.T, -charge)
    return gamma, charge


def pfaffian(matrix):
    """Division-free complementary-minor recursion, independent of elimination."""
    require(matrix.rows == matrix.cols and matrix.rows % 2 == 0)
    equal(matrix.T, -matrix)
    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return sp.Integer(1)
        first = indices[0]
        return reduce(sum(((-1)**(j+1) * matrix[first, indices[j]]
                           * recurse(indices[1:j]+indices[j+1:])
                           for j in range(1, len(indices))
                           if matrix[first, indices[j]] != 0), sp.Integer(0)))
    return recurse(tuple(range(matrix.rows)))


def pfaffian_derivative(matrix, derivative):
    equal(derivative.T, -derivative)
    result = 0
    for i in range(matrix.rows):
        for j in range(i+1, matrix.rows):
            if derivative[i, j] != 0:
                remaining = [k for k in range(matrix.rows) if k not in (i, j)]
                result += (-1)**(i+j+1)*derivative[i, j]*pfaffian(
                    matrix.extract(remaining, remaining))
    return reduce(result)


def fine_eliminate(matrix, fine_coordinates, derivative=None):
    """Eliminate exactly the declared full fine pairs and propagate one jet."""
    require(fine_coordinates % 2 == 0 and fine_coordinates <= matrix.rows)
    matrix = sp.Matrix(matrix)
    if derivative is None:
        derivative = sp.zeros(matrix.rows)
    derivative = sp.Matrix(derivative)
    weight, weight_jet = sp.Integer(1), sp.Integer(0)
    pivots = []
    epsilon = charge_blocks(1)
    for step in range(fine_coordinates//2):
        pivot, pivot_jet = matrix[0, 1], derivative[0, 1]
        require(pivot != 0)
        equal(matrix[:2, :2], pivot*epsilon)
        equal(derivative[:2, :2], pivot_jet*epsilon)
        inverse = -epsilon/pivot
        cross, cross_jet = matrix[:2, 2:], derivative[:2, 2:]
        remainder, remainder_jet = matrix[2:, 2:], derivative[2:, 2:]
        updated = matrix_reduce(remainder + cross.T*inverse*cross)
        updated_jet = matrix_reduce(remainder_jet
            + cross_jet.T*inverse*cross + cross.T*inverse*cross_jet
            - cross.T*inverse*(pivot_jet*epsilon)*inverse*cross)
        weight_jet = reduce(weight_jet*pivot+weight*pivot_jet)
        weight = reduce(weight*pivot)
        matrix, derivative = updated, updated_jet
        pivots.append((pivot, pivot_jet))
    return weight, matrix, weight_jet, derivative, pivots


def bordered(matrix, rows):
    rows = sp.Matrix(rows)
    return matrix.row_join(rows.T).col_join((-rows).row_join(sp.zeros(rows.rows)))


def fraction_free_fine(matrix, fine_coordinates, variables=()):
    """Scaled Pfaffian elimination; every update is an exact polynomial division."""
    original = sp.Matrix(matrix)
    current = sp.Matrix(matrix)
    previous = sp.Integer(1)
    eliminated = []
    remaining = list(range(matrix.rows))
    epsilon = charge_blocks(1)
    stages = []
    for step in range(fine_coordinates//2):
        pivot = current[0, 1]
        cross = current[:2, 2:]
        current = matrix_reduce((pivot*current[2:, 2:]-cross.T*epsilon*cross)/previous)
        eliminated += remaining[:2]
        remaining = remaining[2:]
        previous = pivot
        equal(previous, pfaffian(original.extract(eliminated, eliminated)))
        for i in range(current.rows):
            for j in range(i+1, current.rows):
                indices = eliminated+[remaining[i], remaining[j]]
                equal(current[i, j], pfaffian(original.extract(indices, indices)))
                if variables:
                    # Raises if an uncancelled variable denominator remains.
                    sp.Poly(current[i, j], *variables)
        stages.append({'eliminated_coordinates': len(eliminated),
                       'principal_pfaffian': exact_text(previous)})
    return previous, current, stages


def grassmann_multiply(first, second):
    result = {}
    for a, av in first.items():
        for b, bv in second.items():
            if a & b:
                continue
            inversions = sum((b & ((1 << j)-1)).bit_count()
                             for j in range(a.bit_length()) if a & (1 << j))
            mask = a | b
            result[mask] = result.get(mask, 0)+(-1)**inversions*av*bv
    return {mask: reduce(value) for mask, value in result.items() if reduce(value) != 0}


def grassmann_gaussian(matrix):
    quadratic = {(1 << i) | (1 << j): -matrix[i, j]
                 for i in range(matrix.rows) for j in range(i+1, matrix.rows)
                 if matrix[i, j] != 0}
    result, power = {0: sp.Integer(1)}, {0: sp.Integer(1)}
    for j in range(1, matrix.rows//2+1):
        power = grassmann_multiply(power, quadratic)
        for mask, value in power.items():
            result[mask] = result.get(mask, 0)+value/math.factorial(j)
    return {mask: reduce(value) for mask, value in result.items() if reduce(value) != 0}


def grassmann_rows(rows):
    result = {0: sp.Integer(1)}
    for row in rows.tolist():
        result = grassmann_multiply(result, {1 << j: value for j, value in enumerate(row)
                                            if value != 0})
    return result


def grassmann_coefficient(matrix, rows, gaussian=None):
    gaussian = grassmann_gaussian(matrix) if gaussian is None else gaussian
    # The canonical charge has Pfaffian one. This sign fixes the original
    # vacuum convention for exp(-lambda^T A lambda/2) in every even dimension.
    result = grassmann_multiply(gaussian, grassmann_rows(rows))
    return reduce((-1)**(matrix.rows//2)*result.get((1 << matrix.rows)-1, 0))


def positive_definite_exact(matrix):
    """Sylvester criterion with exact principal determinants, no eigennumerics."""
    equal(matrix.H, matrix)
    for j in range(1, matrix.rows+1):
        require(reduce(matrix[:j, :j].det()) > 0)


def wilson_fine_checks():
    gamma, spin_charge = clifford()
    rotations = [sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                 sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]])]
    rotations.append(rotations[0]*rotations[1])
    for rotation in rotations:
        equal(rotation.T*rotation, sp.eye(3))
        equal(rotation.det(), 1)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        require(rotations[i]*rotations[j] != rotations[j]*rotations[i])
    charge = sp.kronecker_product(spin_charge, sp.eye(3))
    # All four spinor positions and all three adjoint colors are retained.
    order = [3*spin+color for color in range(3) for spin in (0, 3, 2, 1)]
    reordered_charge = charge.extract(order, order)
    equal(reordered_charge, charge_blocks(6))
    equal(pfaffian(spin_charge), -1)
    equal(pfaffian(reordered_charge), 1)
    hopping = sp.zeros(12)
    for direction in range(1, 4):
        hopping += (sp.kronecker_product(sp.eye(4)-gamma[direction], rotations[direction-1])
                    + sp.kronecker_product(sp.eye(4)+gamma[direction], rotations[direction-1].T))/2
    generator = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
    link_jet = -(sp.kronecker_product(sp.eye(4)-gamma[1], generator*rotations[0])
                 - sp.kronecker_product(sp.eye(4)+gamma[1], rotations[0].T*generator))/2
    records = []
    for mass in (sp.Rational(-1, 2592), sp.Integer(0), sp.Rational(1, 2592)):
        wilson = (4+mass)*sp.eye(12)-hopping
        require(wilson*wilson.H != wilson.H*wilson)  # genuinely nonnormal fixture
        skew = matrix_reduce(charge*wilson)
        equal(skew.T, -skew)
        skew = skew.extract(order, order)
        wilson_reordered = matrix_reduce(-reordered_charge*skew)
        # A strict improvement over the universal 1+m lower bound happens in
        # this finite fixture; the theorem does not use that improvement.
        positive_definite_exact((wilson_reordered+wilson_reordered.H)/2
                                -(1+mass)*sp.eye(12))
        factor, empty, _, _, pivots = fine_eliminate(skew, 12)
        equal(empty, sp.zeros(0))
        equal(factor, pfaffian(skew))
        equal(factor**2, skew.det())
        original_ratio = pfaffian(charge*wilson)/pfaffian(charge)
        equal(factor, original_ratio)
        pivot_values = []
        for pivot, _ in pivots:
            require(sp.re(pivot) >= 1+mass)
            require(reduce(pivot*sp.conjugate(pivot))
                    <= sp.Rational(329241025, 6715872)**2)
            pivot_values.append(exact_text(pivot))
        derivatives = {}
        for label, direction in (('mass', sp.eye(12)), ('original_left_link', link_jet)):
            derivative = matrix_reduce(charge*direction).extract(order, order)
            factor_jet = fine_eliminate(skew, 12, derivative)[2]
            independent_jet = pfaffian_derivative(skew, derivative)
            equal(factor_jet, independent_jet)
            equal(factor_jet/factor, sp.trace(wilson.inv()*direction)/2)
            derivatives[label] = exact_text(factor_jet)
        records.append({'mass': exact_text(mass), 'normalized_fine_pfaffian': exact_text(factor),
                        'all_six_pair_pivots': pivot_values, 'pfaffian_derivatives': derivatives})
    # The fine same-time block contains only spatial links, so changing the
    # temporal boundary link sign leaves every displayed input and output equal.
    boundary_blocks = [-sp.kronecker_product((sp.eye(4)-gamma[0])/2, rotations[0]),
                       -sp.kronecker_product((sp.eye(4)+gamma[0])/2, rotations[1].T)]
    for boundary_sign in (-1, 1):
        cross = boundary_sign*boundary_blocks[0].col_join(boundary_blocks[1])
        equal(cross.H*cross, sp.eye(12))
    return {'status': 'passed', 'fixture': 'one spatial site, complete original Wilson fine formula',
            'spatial_coordinates': 12, 'full_spinor_outputs': 4, 'adjoint_colors': 3,
            'all_three_spatial_adjoint_links_pairwise_noncommuting': True,
            'wilson_matrix_nonnormal': True, 'original_temporal_sign_independent_fine_block': True,
            'physical_period_36_gauge_integral': False, 'records': records}


def auxiliary_data(history):
    fine_charge, retained_charge = charge_blocks(2), charge_blocks(2)
    off = sp.Matrix([[0, 0, 1, 2], [0, 0, 3, 4], [-1, -3, 0, 0], [-2, -4, 0, 0]])
    fine = (4+history)*fine_charge+off/4
    cross = sp.Matrix([[1, 0, 2, -1], [0, 1, 1, 2], [2, -1, 0, 1], [1, 2, -1, 0]])/7
    cross += history*sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])/11
    retained = sp.diag(sp.zeros(2), (2+history)*charge_blocks(1))
    full_retained = matrix_reduce(retained-cross.T*fine.inv()*cross)
    matrix = fine.row_join(cross).col_join((-cross.T).row_join(full_retained))
    mass_jet = sp.diag(fine_charge, retained_charge)
    gauge_fine = sp.Matrix([[0, 1, 1, 0], [-1, 0, 0, 1], [-1, 0, 0, -1], [0, -1, 1, 0]])/5
    gauge_cross = sp.Matrix([[1, 2, 0, 0], [0, 0, 1, 0], [0, -1, 0, 1], [1, 0, 0, -1]])/13
    gauge_retained = sp.Matrix([[0, 1, 0, 2], [-1, 0, 1, 0], [0, -1, 0, 1], [-2, 0, -1, 0]])/17
    gauge_jet = gauge_fine.row_join(gauge_cross).col_join((-gauge_cross.T).row_join(gauge_retained))
    probe = sp.zeros(4).row_join(sp.Matrix([[1, 2, 0, 1], [0, 1, 3, -1],
                                           [2, 0, 1, 1], [1, -1, 0, 2]])+history*sp.eye(4))
    probe_jet = sp.zeros(4).row_join(sp.Matrix([[1, 0, 2, 0], [0, -1, 0, 1],
                                               [1, 0, 0, -1], [0, 2, 1, 0]])/19)
    sinks = {
        'c': sp.zeros(4).row_join(sp.Matrix([[1, 1, 0, 2], [2, 0, 1, -1],
                                            [0, 2, 1, 1], [1, 0, 2, 1]])+history*sp.eye(4)),
        's': sp.zeros(4).row_join(sp.Matrix([[0, 1, 2, 0], [3, 0, -1, 1],
                                            [1, 1, 0, 2], [2, -1, 1, 0]])-history*sp.eye(4)),
        'tau': sp.zeros(4).row_join(sp.Matrix([[2, 0, 1, 1], [1, 1, 0, 2],
                                              [0, 2, -1, 0], [1, 0, 2, 3]])+2*history*sp.eye(4)),
    }
    sink_jets = {'c': probe_jet, 's': 2*probe_jet, 'tau': -probe_jet}
    return matrix, retained, mass_jet, gauge_jet, probe, probe_jet, sinks, sink_jets


def fraction_free_and_even_source_checks():
    matrix, retained, mass_jet, gauge_jet, probe, probe_jet, sinks, sink_jets = auxiliary_data(0)
    mass, link = sp.symbols('mass link', real=True)
    polynomial_matrix = matrix+mass*mass_jet+link*gauge_jet
    rows = sp.Matrix([list(sinks['s'].row(0)), list(probe.row(0))])
    row_jet = sp.Matrix([list(sink_jets['s'].row(0)), list(probe_jet.row(0))])
    polynomial_augmented = bordered(polynomial_matrix, rows+link*row_jet)
    prefix, scaled, stages = fraction_free_fine(polynomial_augmented, 4, (mass, link))
    require(sp.Poly(prefix, mass, link).total_degree() <= 2)
    for entry in scaled:
        require(sp.Poly(entry, mass, link).total_degree() <= 4)
    # Compare a complete polynomial source coefficient with the fraction-free
    # retained expression. This checks final cancellation at retained kernels.
    full_source = pfaffian(polynomial_augmented)
    remaining_pairs = scaled.rows//2
    reconstructed = reduce(pfaffian(scaled)/prefix**(remaining_pairs-1))
    equal(reconstructed, full_source)
    require(sp.Poly(reconstructed, mass, link).degree(mass) <= 3)
    require(reconstructed.subs({mass: 0, link: 0}) != 0)
    # Pin the even-source convention by a direct ten-variable Grassmann
    # expansion. External odd source variables are on the left.
    gaussian = grassmann_gaussian(matrix)
    source_exponent = {}
    for external in range(2):
        for position in range(8):
            if rows[external, position] != 0:
                source_exponent[(1 << position) | (1 << (8+external))] = -rows[external, position]
    even_source = {0: sp.Integer(1)}
    for mask, value in source_exponent.items():
        even_source[mask] = value
    for mask, value in grassmann_multiply(source_exponent, source_exponent).items():
        even_source[mask] = even_source.get(mask, 0)+value/2
    coefficient = grassmann_multiply(gaussian, even_source).get((1 << 10)-1, 0)
    ordered = grassmann_coefficient(matrix, rows, gaussian)
    equal(coefficient, -ordered)
    # Connected mass response on two distinct regular auxiliary histories.
    # The source and total vacuum derivatives are independently differentiated
    # as finite Grassmann coefficients, then normalized only after integration.
    weights = [sp.Rational(1, 3), sp.Rational(2, 3)]
    vacuum, vacuum_derivative, source, source_derivative = [], [], [], []
    for history in (0, 1):
        current, _, derivative, _, probe, _, sinks, _ = auxiliary_data(history)
        current[4:6, 4:6] += (history+1)*charge_blocks(1)
        current_gaussian = grassmann_gaussian(current)
        rows = sp.Matrix([list(sinks['s'].row(0)), list(probe.row(1))])
        insertion = {(1 << i) | (1 << j): -derivative[i, j]
                     for i in range(8) for j in range(i+1, 8) if derivative[i, j] != 0}
        gaussian_derivative = grassmann_multiply(current_gaussian, insertion)
        vacuum.append(pfaffian(current))
        vacuum_derivative.append(gaussian_derivative.get((1 << 8)-1, 0))
        source.append(grassmann_coefficient(current, rows, current_gaussian))
        source_derivative.append(grassmann_coefficient(current, rows, gaussian_derivative))
        equal(vacuum_derivative[-1], pfaffian_derivative(current, derivative))
        equal(source_derivative[-1], pfaffian_derivative(bordered(current, rows),
                                                         bordered(derivative, sp.zeros(2, 8))))
    total_vacuum = reduce(sum(w*z for w, z in zip(weights, vacuum)))
    total_vacuum_derivative = reduce(sum(w*z for w, z in zip(weights, vacuum_derivative)))
    total_source = reduce(sum(w*z for w, z in zip(weights, source)))
    total_source_derivative = reduce(sum(w*z for w, z in zip(weights, source_derivative)))
    require(total_vacuum != 0 and total_source*total_vacuum_derivative != 0)
    normalized_derivative = reduce(total_source_derivative/total_vacuum
                                  -total_source*total_vacuum_derivative/total_vacuum**2)
    connected = reduce(total_source_derivative/total_vacuum
                       +(total_source/total_vacuum)*(-total_vacuum_derivative/total_vacuum))
    equal(normalized_derivative, connected)
    require(normalized_derivative != total_source_derivative/total_vacuum)
    return {'status': 'passed', 'fixture': 'auxiliary exact polynomial and source algebra only',
            'fraction_free_stages': stages,
            'all_fraction_free_entries_equal_complementary_pfaffians': True,
            'no_uncancelled_mass_or_link_denominators': True,
            'complete_source_mass_degree': sp.Poly(reconstructed, mass, link).degree(mass),
            'even_external_source_coefficient': exact_text(coefficient),
            'ordered_source_integral': exact_text(ordered),
            'external_source_coefficient_is_negative_ordered_integral': True,
            'auxiliary_connected_mass_response': {
                'integrated_vacuum': exact_text(total_vacuum),
                'integrated_source': exact_text(total_source),
                'normalized_complete_derivative': exact_text(normalized_derivative),
                'wrong_derivative_without_normalization_contact': exact_text(total_source_derivative/total_vacuum)},
            'original_physical_integrated_center': False}


def retained_kernel_and_contact_checks():
    gamma, spin_charge = clifford()
    histories = []
    for history in (0, 1):
        matrix, retained, mass_jet, gauge_jet, probe, probe_jet, sinks, sink_jets = auxiliary_data(history)
        gaussian = grassmann_gaussian(matrix)
        weight, result, _, _, _ = fine_eliminate(matrix, 4)
        equal(result, retained)
        require(pfaffian(matrix) == 0 and pfaffian(retained) == 0)
        positive_definite_exact((-charge_blocks(2)*matrix[:4, :4]
                                +(-charge_blocks(2)*matrix[:4, :4]).H)/2-sp.eye(4))
        correlations, mass_correlations, gauge_correlations = {}, {}, {}
        nonzero_sources = 0
        contacts = 0
        for family, sink in sinks.items():
            correlation, mass_correlation, gauge_correlation = sp.zeros(4), sp.zeros(4), sp.zeros(4)
            for a, b in itertools.product(range(4), repeat=2):
                rows = sp.Matrix([list(sink.row(a)), list(probe.row(b))])
                augmented = bordered(matrix, rows)
                eliminated = fine_eliminate(augmented, 4)
                value = reduce(eliminated[0]*pfaffian(eliminated[1]))
                equal(value, pfaffian(augmented))
                equal(value, grassmann_coefficient(matrix, rows, gaussian))
                correlation[a, b] = value
                nonzero_sources += int(value != 0)
                for label, matrix_jet, row_jet, destination in (
                    ('mass', mass_jet, sp.zeros(2, 8), mass_correlation),
                    ('gauge', gauge_jet, sp.Matrix([list(sink_jets[family].row(a)),
                                                 list(probe_jet.row(b))]), gauge_correlation)):
                    augmented_jet = bordered(matrix_jet, row_jet)
                    w, r, dw, dr, _ = fine_eliminate(augmented, 4, augmented_jet)
                    result_jet = reduce(dw*pfaffian(r)+w*pfaffian_derivative(r, dr))
                    independent_jet = pfaffian_derivative(augmented, augmented_jet)
                    equal(result_jet, independent_jet)
                    # Direct derivative of the finite Grassmann polynomial:
                    insertion = {(1 << i) | (1 << j): -matrix_jet[i, j]
                                 for i in range(8) for j in range(i+1, 8)
                                 if matrix_jet[i, j] != 0}
                    gaussian_jet = grassmann_multiply(gaussian, insertion)
                    direct_jet = grassmann_coefficient(matrix, rows, gaussian_jet)
                    for row_index in range(2):
                        changed = sp.Matrix(rows)
                        changed[row_index, :] = row_jet[row_index, :]
                        direct_jet += grassmann_coefficient(matrix, changed, gaussian)
                    equal(result_jet, direct_jet)
                    destination[a, b] = result_jet
                    if label == 'gauge':
                        matrix_only = pfaffian_derivative(augmented, bordered(matrix_jet, sp.zeros(2, 8)))
                        contacts += int(reduce(result_jet-matrix_only) != 0)
            correlations[family] = correlation
            mass_correlations[family] = mass_correlation
            gauge_correlations[family] = gauge_correlation
        require(nonzero_sources > 0)
        require(contacts > 0)
        # The four-source cubic family and the six-source mass-contact family.
        # Six source rows include a fine pair, as the total mass insertion does.
        source_sets = [probe, probe.col_join(sp.Matrix([[1, 0, 0, 0, 0, 0, 0, 0],
                                                       [0, 1, 0, 0, 0, 0, 0, 0]]))]
        higher = []
        for rows in source_sets:
            augmented = bordered(matrix, rows)
            w, r, _, _, _ = fine_eliminate(augmented, 4)
            value = reduce(w*pfaffian(r))
            equal(value, pfaffian(augmented))
            equal(value, grassmann_coefficient(matrix, rows, gaussian))
            require(value != 0)
            higher.append({'ordered_source_rows': rows.rows, 'coefficient': exact_text(value)})
        readouts = {}
        for family, correlation in correlations.items():
            readouts[family+'1'] = reduce(sp.trace(spin_charge*correlation))
            readouts[family+'2'] = reduce(sp.trace(spin_charge*gamma[0]*correlation))
        histories.append({'auxiliary_history': history, 'vacuum_pfaffian': '0',
                          'retained_pfaffian': '0', 'fine_pfaffian': exact_text(weight),
                          'retained_corank': 4-retained.rank(),
                          'nonzero_complete_two_source_outputs': nonzero_sources,
                          'nonzero_explicit_gauge_source_contacts': contacts,
                          'four_and_six_source_coefficients': higher,
                          'six_original_form_readouts': {k: exact_text(v) for k, v in readouts.items()},
                          '_readouts': readouts})
    weights = [sp.Rational(1, 3), sp.Rational(2, 3)]
    means = {key: reduce(sum(weights[h]*histories[h]['_readouts'][key] for h in (0, 1)))
             for key in histories[0]['_readouts']}
    numerator = reduce(means['s2']*means['tau1']-means['s1']*means['tau2'])
    determinant = reduce(means['c1']*means['tau2']-means['c2']*means['tau1'])
    independent_numerator = reduce(sum(weights[h]*weights[j]*(
        histories[h]['_readouts']['s2']*histories[j]['_readouts']['tau1']
        -histories[h]['_readouts']['s1']*histories[j]['_readouts']['tau2'])
        for h, j in itertools.product((0, 1), repeat=2)))
    independent_determinant = reduce(sum(weights[h]*weights[j]*(
        histories[h]['_readouts']['c1']*histories[j]['_readouts']['tau2']
        -histories[h]['_readouts']['c2']*histories[j]['_readouts']['tau1'])
        for h, j in itertools.product((0, 1), repeat=2)))
    same_numerator = reduce(sum(weights[h]*(
        histories[h]['_readouts']['s2']*histories[h]['_readouts']['tau1']
        -histories[h]['_readouts']['s1']*histories[h]['_readouts']['tau2']) for h in (0, 1)))
    same_determinant = reduce(sum(weights[h]*(
        histories[h]['_readouts']['c1']*histories[h]['_readouts']['tau2']
        -histories[h]['_readouts']['c2']*histories[h]['_readouts']['tau1']) for h in (0, 1)))
    equal(numerator, independent_numerator)
    equal(determinant, independent_determinant)
    require(numerator != same_numerator)
    require(determinant != same_determinant)
    for history in histories:
        del history['_readouts']
    return {'status': 'passed', 'fixture': 'auxiliary eight-Grassmann-position algebra only',
            'all_four_source_spinor_outputs_and_both_readouts_retained': True,
            'mass_and_gauge_jets_match_independent_grassmann_coefficients': True,
            'explicit_source_contact_omission_detected': True, 'histories': histories,
            'two_independent_history_product': {
                'weights': ['1/3', '2/3'], 'signed_numerator': exact_text(numerator),
                'response_determinant': exact_text(determinant),
                'same_history_wrong_numerator': exact_text(same_numerator),
                'same_history_wrong_determinant': exact_text(same_determinant)},
            'original_physical_integrated_center': False}


def schur_and_cost_checks():
    gamma, charge = clifford()
    del gamma
    spin_order = [0, 3, 2, 1]
    equal(charge.extract(spin_order, spin_order), charge_blocks(2))
    # Exhaust all complete-pair elimination orders on the nonnormal original
    # one-site Wilson fine matrix without recomputing equivalent order prefixes.
    rotations = [sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                 sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]])]
    rotations.append(rotations[0]*rotations[1])
    gamma, spin_charge = clifford()
    wilson = 4*sp.eye(12)-sum(((sp.kronecker_product(sp.eye(4)-gamma[i], rotations[i-1])
                            + sp.kronecker_product(sp.eye(4)+gamma[i], rotations[i-1].T))/2
                             for i in range(1, 4)), sp.zeros(12))
    order = [3*spin+color for color in range(3) for spin in (0, 3, 2, 1)]
    wilson = wilson.extract(order, order)
    subset_records = 0
    for size in range(1, 6):
        for pairs in itertools.combinations(range(6), size):
            eliminated = [2*p+s for p in pairs for s in (0, 1)]
            remaining = [j for j in range(12) if j not in eliminated]
            ee = wilson.extract(eliminated, eliminated)
            er = wilson.extract(eliminated, remaining)
            re = wilson.extract(remaining, eliminated)
            rr = wilson.extract(remaining, remaining)
            schur = matrix_reduce(rr-re*ee.inv()*er)
            current_charge = charge_blocks(6-size)
            equal(schur.T*current_charge, current_charge*schur)
            # Stronger strict fixture bound is checked by exact Sylvester
            # determinants, independently of the pair recurrence.
            positive_definite_exact((schur+schur.H)/2-sp.eye(schur.rows))
            equal(schur.inv(), wilson.inv().extract(remaining, remaining))
            for p in range(6-size):
                block = schur[2*p:2*p+2, 2*p:2*p+2]
                equal(block, block[0, 0]*sp.eye(2))
                require(sp.re(block[0, 0]) >= 1)
            subset_records += 1
    require(subset_records == 62)
    small_dense, small_plane = [], []
    for k in range(1, 15):
        direct = sum(math.comb(2*j, 2) for j in range(k))
        closed = k*(k-1)*(4*k-5)//6
        require(direct == closed)
        small_dense.append(closed)
    for b in range(2, 26, 2):
        formulas = [b*(b-2)*(2*b-5)//24,
                    b*(2*b-1)*(7*b-10)//24,
                    b*(38*b*b-45*b+10)//24]
        for c in (1, 2, 3):
            require(formulas[c-1] == sum(math.comb(c*b-2-2*j, 2)
                                        for j in range(b//2)))
        small_plane.append(formulas)
    period, k, b = 36, 6*36**3, 12*36**2
    dense = k*(k-1)*(4*k-5)//6
    plane = ((period-2)*b*(38*b*b-45*b+10)
             + b*(2*b-1)*(7*b-10)+b*(b-2)*(2*b-5))//24
    require(dense == 14624516214239040)
    require(plane == 204984871836480)
    require(Fraction(18145**2, 2592*2591) == Fraction(329241025, 6715872))
    require(Fraction(329241025, 6715872) < 50)
    return {'status': 'passed', 'all_nonempty_proper_complete_pair_subsets': subset_records,
            'schur_accretivity_checked_by_exact_sylvester_criterion': True,
            'all_pair_orders_covered_by_subset_schur_identity': math.factorial(6),
            'uniform_pivot_real_lower': '2591/2592',
            'uniform_pivot_modulus_upper': '329241025/6715872',
            'period_36_arithmetic_counts_only': {'fine_coordinates': 12*36**3,
                'pair_steps': k, 'dense_upper_triangle_updates': dense,
                'spatial_plane_coordinates': b, 'maximum_fine_front': 3*b,
                'plane_order_upper_triangle_updates_bound': plane},
            'physical_center_cost_or_speedup_claimed': False}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-certificate', action='store_true')
    parser.add_argument('--section', choices=['all', 'wilson', 'contacts', 'polynomial', 'schur'], default='all')
    args = parser.parse_args()
    result = {'status': 'passed', 'checker': Path(__file__).name,
              'scientific_scope': 'exact fine elimination and finite method checks',
              'physical_integrated_center_evaluated': False,
              'physical_determinant_margin_proved': False,
              'admissible_tuned_family_constructed': False}
    for label, function in [('wilson', wilson_fine_checks),
                            ('contacts', retained_kernel_and_contact_checks),
                            ('polynomial', fraction_free_and_even_source_checks),
                            ('schur', schur_and_cost_checks)]:
        if args.section in ('all', label):
            result[label] = function()
    result['exact_scientific_groups'] = 4 if args.section == 'all' else 1
    result['internal_assertions'] = ASSERTIONS
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['proof_sha256'] = hashlib.sha256((HERE/'exact_fine_pfaffian_elimination.md').read_bytes()).hexdigest()
    rendered = json.dumps(result, indent=2, sort_keys=True)+'\n'
    if args.write_certificate:
        require(args.section == 'all')
        (HERE/'exact_fine_elimination_certificate.json').write_text(rendered)
    elif args.section == 'all':
        if (HERE/'exact_fine_elimination_certificate.json').read_text() != rendered:
            raise AssertionError('frozen exact fine certificate mismatch')
    print(rendered, end='')


if __name__ == '__main__':
    main()
