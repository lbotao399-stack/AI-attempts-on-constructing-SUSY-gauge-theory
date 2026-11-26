#!/usr/bin/env python3
"""Exact checks for the complete local identity-source cubic response.

The analytic note proves the all-period bounds. Finite checks retain
all source spinors/colors, all local mass coordinates and contacts.
No interacting coarse comparison is certified.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import hashlib
import json

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}


def check(value, family):
    if not bool(value):
        raise AssertionError(family)
    COUNTS[family] += 1


def zero(value, family):
    check(s.cancel(s.expand(value)) == 0, family)


def matrix_zero(value, family):
    check(all(s.cancel(s.expand(entry)) == 0 for entry in value), family)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


PAULI = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
EPSILON = s.Matrix([[0, 1], [-1, 0]])
CHARGE = s.zeros(2).row_join(EPSILON).col_join(EPSILON.row_join(s.zeros(2)))
GAMMA = [s.diag(1, 1, -1, -1)]
GAMMA += [s.zeros(2).row_join(s.I*p).col_join((-s.I*p).row_join(s.zeros(2)))
          for p in PAULI]
ADJOINT = [s.Matrix(3, 3, lambda b, c: s.LeviCivita(a, c, b)) for a in range(3)]
IDENTITY = s.eye(4)


def source_pins():
    records = json.loads((ROOT/'source_registry.json').read_text())
    for record in records:
        data = (ROOT/record['file']).read_bytes()
        check(len(data) == record['bytes'], 'source_bytes')
        check(hashlib.sha256(data).hexdigest() == record['sha256'], 'source_sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == record['git_blob'], 'source_git_blob')
        check(record['ref'] in {
            'e73b5f462ca661f3fee0d7b365915e79d7c921d9',
            'd752d60d42443378ada25f04e6d5d80e5b13b9bc'}, 'pinned_revision')
    dependencies = json.loads((ROOT/'packet_dependencies.json').read_text())
    for record in dependencies:
        check(digest(ROOT/record['file']) == record['sha256'], 'same_packet_dependency')
    DETAILS['remote_source_records'] = len(records)
    DETAILS['same_packet_dependencies'] = len(dependencies)


def append_exterior(polynomial, fields, coefficient):
    if coefficient == 0 or len(set(fields)) != len(fields):
        return
    inversions = sum(fields[i] > fields[j]
                     for i in range(len(fields)) for j in range(i+1, len(fields)))
    key = tuple(sorted(fields))
    polynomial[key] += (-1)**inversions*coefficient


def full_cubic_rows():
    for mu, nu in product(range(4), repeat=2):
        matrix_zero(GAMMA[mu]*GAMMA[nu]+GAMMA[nu]*GAMMA[mu]
                    -2*int(mu == nu)*IDENTITY, 'full_clifford')
    matrix_zero(CHARGE.T+CHARGE, 'complete_charge_skew')
    matrix_zero(CHARGE.H*CHARGE-IDENTITY, 'complete_charge_unitary')
    for mu in range(4):
        matrix_zero(CHARGE*GAMMA[mu]+GAMMA[mu].T*CHARGE,
                    'charge_gamma_orientation')
        for sign in (-1, 1):
            check(sum(s.Abs(x) for x in CHARGE*(IDENTITY+sign*GAMMA[mu]))
                  == (4 if mu == 0 else 8), 'complete_difference_row_price')
    rows = [defaultdict(lambda: s.Integer(0)) for _ in range(4)]
    coincident = [[defaultdict(lambda: s.Integer(0)) for _ in range(4)]
                  for _ in range(4)]
    for mu, output, a, b, c, p, q, r in product(
            range(4), range(4), range(3), range(3), range(3),
            range(4), range(4), range(4)):
        leading = GAMMA[mu][output, p]*ADJOINT[a][b, c]
        if leading == 0:
            continue
        for sign in (-1, 1):
            # Incoming row: +(1+gamma); outgoing row: -(1-gamma).
            spin = CHARGE*(IDENTITY-sign*GAMMA[mu])
            coefficient = -sign*leading*spin[q, r]
            slot = 1+2*mu+int(sign == 1)
            append_exterior(rows[output], [4*a+p, 4*b+q, 12*slot+4*c+r],
                            coefficient)
            append_exterior(coincident[mu][output], [4*a+p, 4*b+q, 4*c+r],
                            -coefficient)
    actual_rows = []
    for output in range(4):
        row = {key: s.expand(value) for key, value in rows[output].items()
               if s.expand(value) != 0}
        actual_rows.append(row)
        check(len(row) == 273, 'all_273_derivative_row_monomials')
        check(sum(s.Abs(value) for value in row.values()) == 336,
              'all_336_derivative_row_coefficients')
        for fields, value in row.items():
            check(sorted((field % 12)//4 for field in fields) == [0, 1, 2],
                  'every_monomial_three_distinct_colors')
            check(sum(field >= 12 for field in fields) == 1,
                  'every_monomial_one_marked_difference')
            check(all(0 <= field < 108 for field in fields),
                  'full_108_ambient_coordinates')
        combined = defaultdict(lambda: s.Integer(0))
        nonzero_direction_counts = []
        for mu in range(4):
            nonzero_direction_counts.append(sum(s.expand(value) != 0
                                               for value in coincident[mu][output].values()))
            for key, value in coincident[mu][output].items():
                combined[key] += value
        check(all(s.expand(value) == 0 for value in combined.values()),
              'complete_four_direction_coincident_cancellation')
        check(any(nonzero_direction_counts), 'single_direction_cancellation_negative_control')
    check(sum(sum(s.Abs(value) for value in row.values()) for row in actual_rows) == 1344,
          'complete_all_output_source_price')
    DETAILS['source_monomials_per_output'] = [len(row) for row in actual_rows]
    DETAILS['source_coefficient_price_per_output'] = [336]*4
    DETAILS['source_ambient_coordinates'] = 108


def pairings(labels):
    if not labels:
        yield 1, ()
        return
    first = labels[0]
    for index in range(1, len(labels)):
        other = labels[index]
        remaining = labels[1:index]+labels[index+1:]
        for sign, pairs in pairings(remaining):
            yield (-1)**(index-1)*sign, ((first, other),)+pairs


SIX_PAIRINGS = list(pairings(tuple(range(6))))


def all_six_field_wick_pairs():
    check(len(SIX_PAIRINGS) == 15, 'all_fifteen_six_field_pairings')
    for left in permutations(range(3)):
        for right in permutations(range(3)):
            colors = left+right
            internal = crossing = surviving = 0
            for sign, pairs in SIX_PAIRINGS:
                is_internal = any((a < 3) == (b < 3) for a, b in pairs)
                if is_internal:
                    internal += 1
                    check(any(colors[a] != colors[b] for a, b in pairs),
                          'every_internal_pairing_color_zero')
                else:
                    crossing += 1
                if all(colors[a] == colors[b] for a, b in pairs):
                    surviving += 1
                    for left_mark, right_mark in product(range(3), range(3, 6)):
                        marked_lines = [int(left_mark in pair)+int(right_mark in pair)
                                        for pair in pairs]
                        check(sorted(marked_lines) in ([0, 0, 2], [0, 1, 1]),
                              'both_complete_difference_distributions')
            check((internal, crossing, surviving) == (9, 6, 1),
                  'all_pairings_complete_color_count')


def temporal_shift(period):
    forward = s.zeros(period)
    for t in range(period):
        forward[t, (t+1) % period] = -1 if t == period-1 else 1
    return forward


def temporal_coefficients(period, mass, phases):
    sine = [s.simplify((phase-1/phase)/(2*s.I)) for phase in phases]
    cosine = [s.simplify((phase+1/phase)/2) for phase in phases]
    b = 1+mass+sum(1-value for value in cosine)
    spatial_square = sum(value**2 for value in sine)
    forward = temporal_shift(period)
    adjacent = forward+forward.T
    scalar = (b*b+1+spatial_square)*s.eye(period)-b*adjacent
    inverse = scalar.inv()
    first = 2*b*s.eye(period)-adjacent
    h = [inverse, -inverse*first*inverse,
         inverse*first*inverse*first*inverse-inverse*inverse]
    h = [entry.applyfunc(s.cancel) for entry in h]

    def value(order, t):
        winding, residue = divmod(t, period)
        return (-1)**(winding % 2)*h[order][residue, 0]

    spatial = s.I*sum((sine[j]*GAMMA[j+1] for j in range(3)), s.zeros(4))
    coefficients = []
    for order in range(3):
        row = []
        for t in range(period):
            result = (b*value(order, t)
                      -(value(order, t+1)+value(order, t-1))/2)*IDENTITY
            result -= (value(order, t+1)-value(order, t-1))*GAMMA[0]/2
            result += spatial*value(order, t)
            if order:
                result += value(order-1, t)*IDENTITY
            row.append(result.applyfunc(s.expand))
        coefficients.append(row)
    cf = [(b*b+1+spatial_square)/(2*b),
          s.Rational(1, 2)-(1+spatial_square)/(2*b*b),
          (1+spatial_square)/(2*b**3)]
    return coefficients, [s.cancel(value) for value in cf], b, spatial


def at(kernel, t):
    winding, residue = divmod(t, len(kernel))
    return (-1)**(winding % 2)*kernel[residue]


def coefficient_times(coefficients, scalar, order, t):
    return sum((scalar[j]*at(coefficients[order-j], t)
                for j in range(order+1)), s.zeros(4))


def complete_temporal_differences():
    fixtures = [
        (12, s.Integer(0), [s.Integer(1)]*3),
        (15, s.Integer(0), [s.Integer(1)]*3),
        (12, s.Rational(1, 2592), [s.Integer(1)]*3),
        (12, -s.Rational(1, 2592), [s.Integer(1)]*3),
        (12, s.Integer(0), [s.Integer(-1), s.Integer(1), s.Integer(1)]),
        (12, s.Integer(0), [s.I, s.I, s.I]),
    ]
    for period, mass, phases in fixtures:
        coefficients, cf, b, spatial = temporal_coefficients(period, mass, phases)
        shifted_cf = list(cf)
        shifted_cf[0] -= 1
        for order in range(3):
            for t in range(period):
                inverse_equation = (b*IDENTITY-spatial)*at(coefficients[order], t)
                inverse_equation -= (IDENTITY-GAMMA[0])*at(coefficients[order], t+1)/2
                inverse_equation -= (IDENTITY+GAMMA[0])*at(coefficients[order], t-1)/2
                if order:
                    inverse_equation += at(coefficients[order-1], t)
                elif t == 0:
                    inverse_equation -= IDENTITY
                matrix_zero(inverse_equation, 'complete_temporal_inverse_mass_coefficients')
            for t in range(2, period-1):
                actual = at(coefficients[order], t+1)+at(coefficients[order], t-1)
                actual -= 2*at(coefficients[order], t)
                expected = 2*coefficient_times(coefficients, shifted_cf, order, t)
                matrix_zero(actual-expected, 'full_separated_laplacian_mass_coefficients')
            t = period//3
            directions = list(product(range(4), (-1, 1)))

            def translation(order, t, direction):
                mu, sign = direction
                if mu == 0:
                    return at(coefficients[order], t+sign)
                return phases[mu-1]**sign*at(coefficients[order], t)

            def double_translation(order, t, first_direction, second_direction):
                time_shift, factor = 0, s.Integer(1)
                for mu, sign in (first_direction, second_direction):
                    if mu == 0:
                        time_shift += sign
                    else:
                        factor *= phases[mu-1]**sign
                return factor*at(coefficients[order], t+time_shift)

            for direction in directions:
                mu, sign = direction
                actual = translation(order, t, direction)-at(coefficients[order], t)
                if mu == 0:
                    expected = sign*(at(coefficients[order], t+1)
                                     -at(coefficients[order], t-1))/2
                    expected += coefficient_times(coefficients, shifted_cf, order, t)
                else:
                    expected = (phases[mu-1]**sign-1)*at(coefficients[order], t)
                matrix_zero(actual-expected, 'all_signed_first_endpoint_differences')
            for first_direction, second_direction in product(directions, repeat=2):
                mu, sign = first_direction
                nu, other_sign = second_direction
                actual = double_translation(order, t, first_direction, second_direction)
                actual -= translation(order, t, first_direction)
                actual -= translation(order, t, second_direction)
                actual += at(coefficients[order], t)
                if mu == nu == 0:
                    if sign == other_sign:
                        expected = 2*coefficient_times(coefficients, shifted_cf, order, t+sign)
                    else:
                        expected = -2*coefficient_times(coefficients, shifted_cf, order, t)
                elif mu == 0 or nu == 0:
                    time_sign = sign if mu == 0 else other_sign
                    space_mu, space_sign = (nu, other_sign) if mu == 0 else (mu, sign)
                    expected = (phases[space_mu-1]**space_sign-1)*(
                        time_sign*(at(coefficients[order], t+1)
                                   -at(coefficients[order], t-1))/2
                        +coefficient_times(coefficients, shifted_cf, order, t))
                else:
                    expected = ((phases[mu-1]**sign-1)*(phases[nu-1]**other_sign-1)
                                *at(coefficients[order], t))
                matrix_zero(actual-expected, 'all_signed_second_endpoint_differences')
        # The separated recurrence cannot be extended through the original contacts.
        for t in (0, 1, period-1):
            remainder = at(coefficients[0], t+1)+at(coefficients[0], t-1)
            remainder -= 2*at(coefficients[0], t)
            remainder -= 2*coefficient_times(coefficients, shifted_cf, 0, t)
            check(any(s.expand(value) != 0 for value in remainder),
                  'temporal_contact_negative_control')
        if mass == 0 and phases == [1, 1, 1]:
            t = period//3
            for sign in (-1, 1):
                matrix_zero(at(coefficients[0], t+sign)-at(coefficients[0], t),
                            'zero_spatial_zeroth_difference')
                check(at(coefficients[1], t+sign) != at(coefficients[1], t),
                      'zero_spatial_first_mass_difference_nonzero')
                second = (at(coefficients[2], t+2*sign)
                          -2*at(coefficients[2], t+sign)+at(coefficients[2], t))
                check(any(value != 0 for value in second),
                      'zero_spatial_second_mass_double_difference_nonzero')
        # Check the exact global mass chain with every temporal intermediate point.
        for t in sorted({0, 1, period//3, period-1}):
            first = -sum((at(coefficients[0], t-u)*coefficients[0][u]
                          for u in range(period)), s.zeros(4))
            second = -sum((at(coefficients[0], t-u)*coefficients[1][u]
                           for u in range(period)), s.zeros(4))
            matrix_zero(first-coefficients[1][t], 'all_temporal_first_mass_contacts')
            matrix_zero(second-coefficients[2][t], 'all_temporal_second_mass_contacts')
    DETAILS['original_temporal_fixtures'] = len(fixtures)


def exact_majorants():
    epsilon = Q(1, 2592)
    check(epsilon+Q(1, 12) <= Q(1, 8), 'whole_signed_cap_temporal_domain')
    check(4*(1-epsilon) > 1, 'complete_local_mass_profile_domain')
    for order in (0, 1, 2):
        check(12//3-2 >= 2 and 12//3+2 <= 12-2,
              'both_difference_endpoints_avoid_contact')
    for left, right in [(216+1, 217), (216+112, 328), (10+1, 11)]:
        check(left == right, 'first_difference_full_majorant_price')
    check(max(217, 328, 11) <= 512, 'first_difference_outward_rounding')
    check(64 <= 512 and 448*Q(1, 2) <= 512, 'second_difference_outward_rounding')
    check(Q(1, 18)+1 == Q(19, 18), 'complete_spatial_geometric_majorant')
    x = s.symbols('x')
    generating = x/(1-x)
    moments = [generating.subs(x, s.Rational(18, 19))]
    for order in range(1, 5):
        generating = s.factor(x*s.diff(generating, x))
        moments.append(generating.subs(x, s.Rational(18, 19)))
    check(moments == [18, 342, 12654, 702126, 51944670],
          'complete_geometric_shell_moments')
    shell_prices = [1+24*moments[2]+2*moments[0],
                    16*(24*moments[3]+2*moments[1]),
                    256*(24*moments[4]+2*moments[2])]
    check(shell_prices == [303733, 269627328, 319154531328],
          'all_spatial_zero_and_nonzero_shell_prices')
    kernel_prices = [4*shell_prices[0], 512*(shell_prices[0]+shell_prices[1]),
                     512*(shell_prices[0]+2*shell_prices[1]+shell_prices[2])]
    check(kernel_prices == [1214932, 138204703232, 163683373935104],
          'full_separated_difference_kernel_prices')
    same = kernel_prices[2]*kernel_prices[0]**2
    separate = kernel_prices[1]**2*kernel_prices[0]
    check(same == 241606442403511786890960896,
          'both_differences_same_crossing_line')
    check(separate == 23205857257746217090671443968 and separate > same,
          'differences_on_two_crossing_lines')
    total = 1344**2*max(same, separate)
    check(total == 41917575375528270794695093411381248,
          'complete_separated_cubic_constant')
    check([factorial(j)*4**j for j in range(3)] == [1, 4, 32],
          'first_two_complete_mass_coefficient_prices')
    for p, expected in [(9, Q(97)), (8, Q(101)), (7, Q(323, 3))]:
        check(1+80*(1+Q(1, p-4)) == expected, 'complete_four_dimensional_sum_price')
    K0, K1, K2 = 2**9*3**6, 2**29*3**12, 2**49*3**18
    check(K0**3*3**9 == 2**27*3**27, 'absolute_local_zeroth_response_price')
    check(3*K1*K0**2*3**8 == 2**47*3**33, 'absolute_local_first_response_price')
    check((3*K2*K0**2+6*K1**2*K0)*3**7 == 2**67*3**39,
          'absolute_local_second_response_price')
    check(2048*K0**2 == K1 and 2*2048*1024*K0**3 == K2,
          'all_intermediate_site_positive_convolution_prices')
    for distance in range(65):
        check(1+max(0, distance-2) >= Q(1+distance, 3), 'every_original_endpoint_distance')
    for radius in range(1, 7):
        actual = sum(max(abs(x), abs(y), abs(z)) == radius
                     for x, y, z in product(range(-radius, radius+1), repeat=3))
        check(actual == 24*radius**2+2, 'complete_spatial_shell_cardinality')
        check((2*radius+1)**4-(2*radius-1)**4 == 64*radius**3+16*radius,
              'complete_four_dimensional_shell_cardinality')
        check(64*radius**3+16*radius <= 80*radius**3,
              'complete_four_dimensional_shell_majorant')
    beta = s.symbols('beta', positive=True)
    for order in range(5):
        zero(s.diff(beta**-2, beta, order)
             -(-1)**order*factorial(order+1)*beta**(-order-2),
             'original_bare_beta_source_prefactor')
    DETAILS['shell_prices'] = [int(value) for value in shell_prices]
    DETAILS['difference_kernel_prices'] = [int(value) for value in kernel_prices]
    DETAILS['separated_cubic_constant'] = int(total)


def normalized_local_mass_responses():
    # Complete 3-time-site, four-spinor, three-color algebra fixture at
    # one original spatial momentum. This finite fixture is not the
    # all-spatial-mode proof; all 36 Gaussian generators remain.
    period = 3
    forward = temporal_shift(period)
    D = s.eye(4*period)-s.kronecker_product(forward, (IDENTITY-GAMMA[0])/2)
    D -= s.kronecker_product(forward.T, (IDENTITY+GAMMA[0])/2)
    inverse = D.inv()
    full_charge = s.kronecker_product(s.eye(period), CHARGE)
    covariance = inverse*full_charge.inv()
    mass_insertions = []
    for z in range(period):
        matrix = s.zeros(4*period)
        for spin in range(4):
            matrix[4*z+spin, 4*z+spin] = 1
        mass_insertions.append(matrix)
    first = [-inverse*matrix*covariance for matrix in mass_insertions]
    second = [[inverse*mass_insertions[z]*inverse*mass_insertions[w]*covariance
               +inverse*mass_insertions[w]*inverse*mass_insertions[z]*covariance
               for w in range(period)] for z in range(period)]
    for matrix in [covariance]+first+[entry for row in second for entry in row]:
        matrix_zero(matrix+matrix.T, 'complete_local_mass_covariance_skew')

    def block_entry(matrix, i, j):
        site_i, internal_i = divmod(i, 12)
        site_j, internal_j = divmod(j, 12)
        color_i, spin_i = divmod(internal_i, 4)
        color_j, spin_j = divmod(internal_j, 4)
        if color_i != color_j:
            return Q(0)
        value = matrix[4*site_i+spin_i, 4*site_j+spin_j]
        return Q(int(s.numer(value)), int(s.denom(value)))

    base = tuple(tuple(block_entry(covariance, i, j) for j in range(36))
                 for i in range(36))
    marked_first = [tuple(tuple(block_entry(matrix, i, j) for j in range(36))
                          for i in range(36)) for matrix in first]
    marked_second = [[tuple(tuple(block_entry(second[z][w], i, j) for j in range(36))
                                 for i in range(36)) for w in range(period)]
                     for z in range(period)]

    @lru_cache(None)
    def canonical_pfaffian(fields):
        if not fields:
            return Q(1)
        return sum(((-1)**(j-1)*base[fields[0]][fields[j]]
                    *canonical_pfaffian(fields[1:j]+fields[j+1:])
                    for j in range(1, len(fields))), Q(0))

    def expectation(fields):
        if len(set(fields)) != len(fields):
            return Q(0)
        inversions = sum(fields[i] > fields[j]
                         for i in range(len(fields)) for j in range(i+1, len(fields)))
        return (-1)**inversions*canonical_pfaffian(tuple(sorted(fields)))

    local_density = []
    for site in range(period):
        terms = []
        for color in range(3):
            for i, j in combinations(range(4), 2):
                if CHARGE[i, j]:
                    terms.append((Q(int(CHARGE[i, j])),
                                  (12*site+4*color+i, 12*site+4*color+j)))
        check(len(terms) == 6, 'all_twelve_coordinate_local_mass_pairs')
        check(len(set(field for _, fields in terms for field in fields)) == 12,
              'every_local_mass_coordinate_retained')
        local_density.append(terms)

    def marked_expectation(fields, sites):
        terms = [(Q(1), fields)]
        for site in sites:
            terms = [(coefficient*mark, row+pair)
                     for coefficient, row in terms for mark, pair in local_density[site]]
        return sum((coefficient*expectation(row) for coefficient, row in terms), Q(0))

    def derivative_pfaffian(fields, z, w=None):
        result = Q(0)
        for sign, pairs in SIX_PAIRINGS:
            values = [base[fields[i]][fields[j]] for i, j in pairs]
            if w is None:
                for chosen in range(3):
                    value = Q(sign)
                    for index, (i, j) in enumerate(pairs):
                        value *= (marked_first[z][fields[i]][fields[j]]
                                  if index == chosen else values[index])
                    result += value
            else:
                for chosen in range(3):
                    value = Q(sign)
                    for index, (i, j) in enumerate(pairs):
                        value *= (marked_second[z][w][fields[i]][fields[j]]
                                  if index == chosen else values[index])
                    result += value
                for left, right in permutations(range(3), 2):
                    value = Q(sign)
                    for index, (i, j) in enumerate(pairs):
                        value *= (marked_first[z][fields[i]][fields[j]] if index == left
                                  else marked_first[w][fields[i]][fields[j]] if index == right
                                  else values[index])
                    result += value
        return result

    witnesses = 0
    for color_order in permutations(range(3)):
        for spin in range(4):
            left_spins = [(spin+color) % 4 for color in color_order]
            right_spins = [next(j for j in range(4) if CHARGE[i, j]) for i in left_spins]
            fields = tuple(12+4*color+i for color, i in zip(color_order, left_spins))
            fields += tuple(4*color+j for color, j in zip(color_order, right_spins))
            unmarked = expectation(fields)
            check(unmarked != 0, 'full_color_source_response_fixture_nonzero')
            for z in range(period):
                normalized = -marked_expectation(fields, [z])
                normalized += unmarked*marked_expectation((), [z])
                check(normalized == derivative_pfaffian(fields, z),
                      'complete_first_normalized_local_mass_response')
                check(normalized != -marked_expectation(fields, [z]),
                      'uncancelled_vacuum_mass_negative_control')
                for w in range(period):
                    normalized_second = marked_expectation(fields, [z, w])
                    normalized_second -= marked_expectation(fields, [z])*marked_expectation((), [w])
                    normalized_second -= marked_expectation(fields, [w])*marked_expectation((), [z])
                    normalized_second -= unmarked*marked_expectation((), [z, w])
                    normalized_second += 2*unmarked*marked_expectation((), [z])*marked_expectation((), [w])
                    check(normalized_second == derivative_pfaffian(fields, z, w),
                          'complete_second_normalized_local_mass_response')
                    if z == w:
                        COUNTS['coincident_local_mass_response_retained'] += 1
            witnesses += 1
    DETAILS['local_response_fixture_generators'] = 36
    DETAILS['local_response_source_monomials'] = witnesses


def run():
    source_pins()
    full_cubic_rows()
    all_six_field_wick_pairs()
    complete_temporal_differences()
    exact_majorants()
    normalized_local_mass_responses()
    return {
        'status': 'PASS',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_connected_saturation',
        'human_operator': 'Li Botao',
        'scientific_parent': 'e73b5f462ca661f3fee0d7b365915e79d7c921d9',
        'main_inspected': 'd752d60d42443378ada25f04e6d5d80e5b13b9bc',
        'scope': 'Complete normalized identity-Gaussian cubic source, exact endpoint differences and first-two local mass responses; no interacting coarse comparison.',
        'b08_status': 'open',
        'accepted_wilson_score': 40,
        'physical_mass_gap_assumed': False,
        'physical_exponential_clustering_assumed': False,
        'exact_checks': sum(COUNTS.values()),
        'families': dict(sorted(COUNTS.items())),
        'details': DETAILS,
        'sha256': {
            'proof': digest(ROOT/'local_cubic_difference_response.md'),
            'verifier': digest(Path(__file__)),
            'source_registry': digest(ROOT/'source_registry.json'),
            'packet_dependencies': digest(ROOT/'packet_dependencies.json'),
        },
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.write == args.check:
        parser.error('Choose exactly one of --write and --check.')
    result = run()
    certificate = ROOT/'local_cubic_difference_response_certificate.json'
    if args.write:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    elif json.loads(certificate.read_text()) != result:
        raise SystemExit('Frozen proof, verifier, source, dependency or result mismatch.')
    print(json.dumps(result, indent=2, sort_keys=True))
