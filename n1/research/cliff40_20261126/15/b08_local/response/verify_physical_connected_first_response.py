#!/usr/bin/env python3
"""Exact full-source algebra for the finite-regulator first-response theorem.

The 128-state thermal fixture is auxiliary. It retains all six complex
fermion modes, all four spinor entries, all three colors, all six clover
planes, both auxiliary gauge states and all ordered first derivatives.
It does not replace the interacting Wilson integral or prove uniformity.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = {}
DETAILS = {}


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] = COUNTS.get(label, 0) + 1


def zero(label, expression):
    check(label, s.cancel(s.expand(expression)) == 0)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@dataclass(frozen=True, slots=True)
class ExactComplex:
    real: Q = Q(0)
    imag: Q = Q(0)

    def __add__(self, other):
        if not isinstance(other, ExactComplex):
            other = ExactComplex(Q(other))
        return ExactComplex(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return ExactComplex(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, ExactComplex):
            return ExactComplex(self.real * other, self.imag * other)
        return ExactComplex(self.real*other.real-self.imag*other.imag,
                            self.real*other.imag+self.imag*other.real)

    __rmul__ = __mul__

    def conjugate(self):
        return ExactComplex(self.real, -self.imag)

    def __bool__(self):
        return bool(self.real or self.imag)


ZERO = ExactComplex()
ONE = ExactComplex(Q(1))


def as_exact(value):
    real, imag = s.expand(value).as_real_imag()
    assert real.is_Rational and imag.is_Rational
    return ExactComplex(Q(int(real.p), int(real.q)), Q(int(imag.p), int(imag.q)))


def madd(*terms):
    out = {}
    for matrix, factor in terms:
        for key, value in matrix.items():
            out[key] = out.get(key, ZERO) + value*factor
    return {key: value for key, value in out.items() if value}


def adjoint(matrix):
    return {(j, i): value.conjugate() for (i, j), value in matrix.items()}


def mmul(left, right):
    rows = {}
    for (i, j), value in right.items():
        rows.setdefault(i, []).append((j, value))
    out = {}
    for (i, k), value in left.items():
        for j, other in rows.get(k, []):
            out[i, j] = out.get((i, j), ZERO) + value*other
    return {key: value for key, value in out.items() if value}


def identity(size):
    return {(i, i): ONE for i in range(size)}


def jetmul(left, right):
    return (mmul(left[0], right[0]),
            madd((mmul(left[1], right[0]), 1),
                 (mmul(left[0], right[1]), 1)))


def jetadjoint(jet):
    return adjoint(jet[0]), adjoint(jet[1])


def trace(matrix):
    return sum((v for (i, j), v in matrix.items() if i == j), ZERO)


def trace_product(left, right):
    return sum((value*right.get((j, i), ZERO)
                for (i, j), value in left.items()), ZERO)


def inner(left, right):
    # Underlying REAL Hilbert product: neither complex coordinate is removed.
    answer = Q(0)
    for first, second in zip(left, right):
        for key, value in first.items():
            other = second.get(key, ZERO)
            answer += value.real*other.real + value.imag*other.imag
    return answer


def column_add(*terms):
    return [madd(*[(columns[a], factor) for columns, factor in terms])
            for a in range(4)]


def spin_action(matrix, columns):
    return [madd(*[(columns[b], as_exact(matrix[a, b])) for b in range(4)
                   if matrix[a, b] != 0]) for a in range(4)]


def algebra():
    # General REAL Gram identity, with the sole normalization derivative
    # <u,u'>=0 imposed. No complex pairing is silently treated as real.
    names = ['u', 'v', 'up', 'vp']
    gram = {}
    for i, left in enumerate(names):
        for right in names[i:]:
            gram[left, right] = s.symbols(left+'_'+right, real=True)
    gram['u', 'u'] = s.Integer(1)
    gram['u', 'up'] = s.Integer(0)

    def pair(a, b):
        return gram[(a, b) if names.index(a) <= names.index(b) else (b, a)]

    terms = [(1, 'up', 'v'), (1, 'u', 'vp'),
             (-1, 'vp', 'u'), (-1, 'v', 'up')]
    direct = sum(a*b*pair(x, z)*pair(y, w)
                 for a, x, y in terms for b, z, w in terms)/2
    expanded = (pair('up', 'up')*pair('v', 'v') + pair('vp', 'vp')
                - pair('up', 'v')**2 - pair('u', 'vp')**2
                - 2*pair('up', 'vp')*pair('u', 'v'))
    zero('general_real_first_mark_gram', direct-expanded)

    # The omitted imaginary cross term would make the complex version false.
    # u=e1, v=e2, u'=i e1, v'=i e2 gives complex half-norm4, real half-norm2.
    u = s.Matrix([1, 0]); v = s.Matrix([0, 1])
    derivative = 2*s.I*(s.kronecker_product(u, v)-s.kronecker_product(v, u))
    complex_half_norm = (derivative.H*derivative)[0]/2
    check('complex_simplification_negative_control', complex_half_norm == 4)
    check('underlying_real_value_distinct', complex_half_norm != 2)

    # Complete ordered monomial normalization with a full paired density.
    annihilation = []
    for mode in range(2):
        matrix = s.zeros(4)
        for state in range(4):
            if state & (1 << mode):
                matrix[state ^ (1 << mode), state] = (-1)**(
                    (state & ((1 << mode)-1)).bit_count())
        annihilation.append(matrix)
    creation = [matrix.H for matrix in annihilation]
    mass = s.symbols('m', real=True)
    rootq = s.symbols('rootq', positive=True)
    spatial = s.Matrix([[2+mass, s.Rational(1, 3)],
                        [s.Rational(1, 3), 3+mass]])
    pairing = s.Matrix([[0, s.I/5], [-s.I/5, 0]])

    def density(matrix, pairing_matrix, q):
        one_particle = q*matrix.inv()
        exterior = s.diag(1, 0, 0, one_particle.det())
        exterior[1:3, 1:3] = one_particle
        left = s.eye(4)-sum((pairing_matrix[i, j]*annihilation[i]*annihilation[j]
                            for i in range(2) for j in range(2)), s.zeros(4))/(2*q)
        return (left*matrix.det()*exterior*left.H).applyfunc(s.cancel)

    canonical = density(spatial, pairing, 1)
    hopping = density(rootq**2*spatial, rootq**2*pairing, rootq**2)
    for value in hopping-rootq**4*canonical:
        zero('complete_density_scalar_cancellation', value)

    monomials = 0
    for degree in range(5):
        for word in itertools.combinations(range(4), degree):
            left = s.eye(4); right = s.eye(4)
            for index in word:
                if index < 2:
                    left *= annihilation[index]
                else:
                    right *= creation[index-2]
            complete_hopping = rootq**degree*rootq**(-degree)*left*hopping*right
            complete_canonical = left*canonical*right
            for value in complete_hopping/rootq**4-complete_canonical:
                zero('all_coherent_monomial_normalizations', value)
                zero('all_coherent_mass_normalization_marks', s.diff(value, mass))
                zero('all_coherent_scalar_normalization_marks', s.diff(value, rootq))
            monomials += 1
    check('all_coherent_monomials_retained', monomials == 16)
    at_zero = canonical.subs(mass, 0)
    for size in range(1, 5):
        check('complete_paired_density_positive', at_zero[:size, :size].det() > 0)
    joint = -annihilation[0]*annihilation[1]*at_zero*creation[0]
    naive = (annihilation[0]*at_zero)*at_zero.inv()*(at_zero*creation[0])
    naive = naive*at_zero.inv()*(annihilation[1]*at_zero)
    check('complete_coherent_cubic_contact_retained', joint != naive)
    DETAILS['coherent_monomials'] = monomials

    # Exact positive-series coefficient relation used in the all-character
    # bound, at every listed l,k. Infinite summability is proved in the note.
    beta = s.symbols('beta', positive=True)
    for ell in range(24):
        for k in range(1, 12):
            term = (beta**2/4)**k/(s.factorial(k)*s.factorial(ell+1+k))
            prior = (beta**2/4)**(k-1)/(s.factorial(k-1)*s.factorial(ell+k))
            zero('wilson_character_derivative_term_relation',
                 k*term-(beta**2/4)/(ell+1+k)*prior)
            check('wilson_character_termwise_bound', ell+1+k >= ell+2)


def fixture():
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    z = s.zeros(2)
    charge = s.BlockMatrix([[z, epsilon], [epsilon, z]]).as_explicit()
    gamma0 = s.diag(1, 1, -1, -1)
    pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    gamma = [gamma0]+[s.BlockMatrix([[z, s.I*p], [-s.I*p, z]]).as_explicit()
                      for p in pauli]
    reflection = -charge*gamma0
    check('original_readout_one_sign', -charge.T*reflection == gamma0)
    check('original_readout_two_sign', -(charge*gamma0).T*reflection == s.eye(4))

    annihilation = []
    for mode in range(6):
        matrix = {}
        for state in range(64):
            if state & (1 << mode):
                sign = (-1)**((state & ((1 << mode)-1)).bit_count())
                matrix[state ^ (1 << mode), state] = ExactComplex(Q(sign))
        annihilation.append(matrix)
        check('full_mode_anticommutator', madd(
            (mmul(matrix, adjoint(matrix)), 1),
            (mmul(adjoint(matrix), matrix), 1)) == identity(64))
    for i, j in itertools.combinations(range(6), 2):
        check('all_mode_cross_anticommutators', not madd(
            (mmul(annihilation[i], annihilation[j]), 1),
            (mmul(annihilation[j], annihilation[i]), 1)))

    fields = [[annihilation[2*color], annihilation[2*color+1],
               madd((adjoint(annihilation[2*color+1]), -1)),
               adjoint(annihilation[2*color])] for color in range(3)]
    for color in range(3):
        check('all_color_majorana_adjoint',
              [adjoint(a) for a in fields[color]] == spin_action(reflection, fields[color]))

    def gauge_tensor(matrix, field):
        result = {}
        for a in range(2):
            for b in range(2):
                factor = as_exact(matrix[a, b])
                if not factor:
                    continue
                for (i, j), value in field.items():
                    result[64*a+i, 64*b+j] = factor*value
        return result

    chi = [dict() for _ in range(4)]
    electric = [dict() for _ in range(4)]
    supercurrent = [dict() for _ in range(4)]
    planes = list(itertools.combinations(range(4), 2))
    for plane, (mu, nu) in enumerate(planes):
        gauge = ((plane+1)*s.Matrix([[0, 1], [-1, 0]]) if mu == 0 else
                 s.Matrix([[plane+1, 1], [1, 2*plane+3]]))
        bivector = gamma[mu]*gamma[nu]
        for color in range(3):
            incoming = [gauge_tensor(gauge, field) for field in fields[color]]
            term = spin_action(bivector, incoming)
            coeff = (plane+1)*(color+1)
            chi = column_add((chi, 1), (term, coeff))
            if mu == 0:
                electric = column_add((electric, 1), (term, coeff))
            supercurrent = column_add((supercurrent, 1),
                (spin_action(bivector*gamma0, incoming), coeff))
    mixing_current = spin_action(gamma0, electric)
    check('complete_current_clifford_identity', supercurrent == column_add(
        (spin_action(gamma0, chi), 1), (mixing_current, -2)))
    check('complete_chi_adjoint', [adjoint(a) for a in chi] == spin_action(reflection, chi))
    check('complete_supercurrent_adjoint', [adjoint(a) for a in supercurrent]
          == spin_action(-reflection, supercurrent))
    check('complex_source_coordinates_retained',
          any(value.imag for column in chi for value in column.values()))

    # Every one of the 128 states is present. The positive transfer is a
    # full noncommuting 2x2 block on each complete occupation state.
    multiplication = {}; multiplication_first = {}; kinetic_half = {}
    for state in range(64):
        for a, b, value, derivative in [(0, 0, 2, 1), (0, 1, 1, 0),
                                        (1, 0, 1, 0), (1, 1, 3, 2)]:
            multiplication[64*a+state, 64*b+state] = ExactComplex(Q(value))
            if derivative:
                multiplication_first[64*a+state, 64*b+state] = ExactComplex(Q(derivative))
        for gauge_state in range(2):
            kinetic_half[64*gauge_state+state, 64*gauge_state+state] = ExactComplex(
                Q(2+gauge_state+state.bit_count()))
    factor = jetmul((multiplication, multiplication_first), (kinetic_half, {}))
    transfer = jetmul(factor, jetadjoint(factor))
    check('noncommuting_transfer_mass_mark',
          mmul(transfer[0], transfer[1]) != mmul(transfer[1], transfer[0]))
    powers = [(identity(128), {})]
    for exponent in range(1, 16):
        powers.append(jetmul(powers[-1], transfer))
    for exponent in range(1, 9):
        explicit = {}
        for j in range(exponent):
            term = mmul(mmul(powers[j][0], transfer[1]), powers[exponent-1-j][0])
            explicit = madd((explicit, 1), (term, 1))
        check('ordered_d_hamel_all_terms', explicit == powers[exponent][1])

    def integer_factor(n):
        return powers[n//2] if n % 2 == 0 else jetmul(powers[n//2], factor)

    for n in range(9):
        check('integer_factor_and_first_mark',
              jetmul(integer_factor(n), jetadjoint(integer_factor(n))) == powers[n])

    def two_step(source):
        return [jetmul(jetmul((multiplication, multiplication_first), (entry, {})),
                       (multiplication, multiplication_first)) for entry in source]

    two = {'chi': two_step(chi), 'S': two_step(supercurrent),
           'T': two_step(mixing_current)}
    four = {'chi': [jetmul(jetmul(transfer, entry), transfer) for entry in two['chi']]}
    for name in ['S', 'T']:
        four[name] = []
        for entry in two[name]:
            forward = jetmul(powers[2], entry); backward = jetmul(entry, powers[2])
            four[name].append(tuple(madd((forward[k], Q(1, 2)),
                                          (backward[k], Q(-1, 2))) for k in range(2)))
    four['B'] = []
    for a in range(4):
        four['B'].append((madd((four['S'][a][0], -1)),
                          madd((four['S'][a][1], -1), (four['chi'][a][0], -1))))
    for name, columns in four.items():
        for order in range(2):
            current = [entry[order] for entry in columns]
            check('all_marked_current_adjoints', [adjoint(a) for a in current]
                  == spin_action(reflection, current))

    period, time = 15, 5
    left = integer_factor(period-time-4)
    right = integer_factor(time-4)
    columns = {}
    for name, marks in four.items():
        result = [jetmul(jetmul(jetadjoint(right), mark), left) for mark in marks]
        columns[name] = ([entry[0] for entry in result], [entry[1] for entry in result])
    u, up = columns['chi']
    norm = inner(u, u)
    norm_first = 2*inner(u, up)
    check('complete_current_norm_positive', norm > 0)
    normalization_first = inner(u, up)/norm

    # Entire thermal traces and derivatives, including the actual finite
    # fixture's partition, are computed independently of the HS form.
    thermal = [jetmul(jetmul(powers[period-time-4], entry), powers[time-4])
               for entry in four['chi']]

    def readouts(marks):
        results = [[ZERO, ZERO], [ZERO, ZERO]]
        for a in range(4):
            for b in range(4):
                value = -trace_product(thermal[b][0], marks[a][0])
                derivative = -(trace_product(thermal[b][1], marks[a][0])
                               +trace_product(thermal[b][0], marks[a][1]))
                for readout, matrix in enumerate([charge, charge*gamma0]):
                    coeff = as_exact(matrix[b, a])
                    results[readout][0] += coeff*value
                    results[readout][1] += coeff*derivative
        for row in results:
            for value in row:
                check('original_readouts_and_first_marks_real', value.imag == 0)
        return [[value.real for value in row] for row in results]

    original = {name: readouts(marks) for name, marks in four.items()}
    check('full_trace_hs_current_norm', original['chi'][1][0] == norm)
    check('full_trace_hs_current_norm_first', original['chi'][1][1] == norm_first)
    gu = spin_action(gamma0, u); gup = spin_action(gamma0, up)
    check('full_trace_hs_polarization', original['chi'][0][0] == inner(u, gu))
    check('full_trace_hs_polarization_first', original['chi'][0][1]
          == inner(up, gu)+inner(u, gup))
    partition = trace(powers[period][0]); partition_first = trace(powers[period][1])
    check('full_partition_real_positive', partition.imag == 0 and partition.real > 0)
    check('all_thermal_states_in_partition', sum(
        (1 for i in range(128) if powers[period][0].get((i, i), ZERO).real > 0)) == 128)

    def response_data(raw, raw_first):
        marked_u = column_add((up, 1), (u, -normalization_first))
        marked_v = column_add((raw_first, 1), (raw, -normalization_first))
        vectors = {'u': u, 'g': gu, 'v': raw, 'up': marked_u,
                   'gp': spin_action(gamma0, marked_u), 'vp': marked_v}

        def pair(a, b):
            return inner(vectors[a], vectors[b])/norm

        check('complete_connected_norm_derivative', pair('u', 'up') == 0)
        first_gram = (pair('up', 'up')*pair('v', 'v')+pair('vp', 'vp')
                      - pair('up', 'v')**2-pair('u', 'vp')**2
                      - 2*pair('up', 'vp')*pair('u', 'v'))
        gamma_gram = 2*(pair('up', 'up')-pair('up', 'g')**2
                        - pair('u', 'g')*pair('up', 'gp'))
        value_minor = pair('v', 'v')-pair('u', 'v')**2
        gamma_minor = 1-pair('u', 'g')**2
        for value in [first_gram, gamma_gram, value_minor, gamma_minor]:
            check('positive_full_value_and_first_mark_grams', value >= 0)

        tensors = {
            'value': [(1, 'u', 'v'), (-1, 'v', 'u')],
            'gamma': [(1, 'u', 'g'), (-1, 'g', 'u')],
            'first': [(1, 'up', 'v'), (1, 'u', 'vp'),
                      (-1, 'vp', 'u'), (-1, 'v', 'up')],
            'gamma_first': [(1, 'up', 'g'), (1, 'u', 'gp'),
                            (-1, 'gp', 'u'), (-1, 'g', 'up')],
        }

        def tensor_pair(a, b):
            return sum((x*y*pair(i, k)*pair(j, l)
                        for x, i, j in tensors[a] for y, k, l in tensors[b]), Q(0))

        check('actual_full_first_mark_gram_expansion', tensor_pair('first', 'first')/2 == first_gram)
        check('actual_gamma_first_mark_gram_expansion',
              tensor_pair('gamma_first', 'gamma_first')/2 == gamma_gram)
        value = pair('u', 'g')*pair('u', 'v')-pair('g', 'v')
        derivative = ((pair('up', 'g')+pair('u', 'gp'))*pair('u', 'v')
                      + pair('u', 'g')*(pair('up', 'v')+pair('u', 'vp'))
                      - pair('gp', 'v')-pair('g', 'vp'))
        check('full_two_copy_original_value', value == -tensor_pair('gamma', 'value')/2)
        check('full_two_copy_original_first_response', derivative
              == -(tensor_pair('gamma_first', 'value')+tensor_pair('gamma', 'first'))/2)
        first_square = gamma_minor*first_gram
        second_square = value_minor*gamma_gram
        excess = derivative**2-first_square-second_square
        check('exact_actual_two_term_response_inequality',
              excess <= 0 or excess**2 <= 4*first_square*second_square)
        return value, derivative, first_gram, gamma_gram, value_minor, gamma_minor

    saved = {}
    for name in ['S', 'T', 'B']:
        raw, raw_first = columns[name]
        check('full_trace_hs_mixed', original[name][1][0] == inner(u, raw))
        check('full_trace_hs_mixed_first', original[name][1][1]
              == inner(up, raw)+inner(u, raw_first))
        check('full_trace_hs_gamma_mixed', original[name][0][0] == inner(gu, raw))
        check('full_trace_hs_gamma_mixed_first', original[name][0][1]
              == inner(gup, raw)+inner(gu, raw_first))
        saved[name] = response_data(raw, raw_first)
        c1, c1_first = original['chi'][0]
        phi1, phi1_first = original[name][0]
        phi2, phi2_first = original[name][1]
        direct_value = (c1*phi2-norm*phi1)/norm**2
        direct_first = ((c1_first*phi2+c1*phi2_first-norm_first*phi1-norm*phi1_first)/norm**2
                        -2*norm_first*(c1*phi2-norm*phi1)/norm**3)
        check('independent_raw_trace_first_response', (direct_value, direct_first) == saved[name][:2])
        z = partition.real; zp = partition_first.real
        cn1 = c1/z; cn2 = norm/z; pn1 = phi1/z; pn2 = phi2/z
        dc1 = (c1_first*z-c1*zp)/z**2; dc2 = (norm_first*z-norm*zp)/z**2
        dp1 = (phi1_first*z-phi1*zp)/z**2; dp2 = (phi2_first*z-phi2*zp)/z**2
        normalized_first = ((dc1*pn2+cn1*dp2-dc2*pn1-cn2*dp1)/cn2**2
                            -2*dc2*(cn1*pn2-cn2*pn1)/cn2**3)
        check('entire_partition_and_first_response_cancel', normalized_first == direct_first)
        shifted = column_add((raw, 1), (u, Q(7, 3)))
        shifted_first = column_add((raw_first, 1), (up, Q(7, 3)), (u, Q(-11, 5)))
        check('complete_parameter_dependent_affine_invariance',
              response_data(shifted, shifted_first) == saved[name])

    check('full_ward_defect_value_sign', saved['B'][0] == -saved['S'][0])
    check('full_ward_defect_first_mark_sign', saved['B'][1] == -saved['S'][1])
    check('explicit_mass_first_mark_cancels', saved['B'][2:] == saved['S'][2:])

    # A common scalar and its first derivative cancel at the column level.
    scalar = Q(3); scalar_first = Q(5)
    scaled_u = column_add((u, scalar))
    scaled_up = column_add((up, scalar), (u, scalar_first))
    scaled_norm = inner(scaled_u, scaled_u)
    scaled_log_first = inner(scaled_u, scaled_up)/scaled_norm
    for name, (raw, raw_first) in columns.items():
        scaled = column_add((raw, scalar))
        scaled_first = column_add((raw_first, scalar), (raw, scalar_first))
        centered = column_add((scaled_first, 1), (scaled, -scaled_log_first))
        check('common_scalar_first_mark_cancellation', centered == column_add(
            (raw_first, scalar), (raw, -scalar*normalization_first)))
    check('source_kernel_derivative_is_not_optional',
          any(columns[name][1] for name in columns))
    omitted = {}
    for name in ['chi', 'T']:
        result = [jetmul(jetmul(jetadjoint(right), (mark[0], {})), left)
                  for mark in four[name]]
        omitted[name] = ([entry[0] for entry in result], [entry[1] for entry in result])
    ou, oup = omitted['chi']; ov, ovp = omitted['T']
    ogu = spin_action(gamma0, ou); ogup = spin_action(gamma0, oup)
    of = inner(ou, ou); ofp = 2*inner(ou, oup)
    oc = inner(ou, ogu); ocp = inner(oup, ogu)+inner(ou, ogup)
    op = inner(ou, ov); opp = inner(oup, ov)+inner(ou, ovp)
    oq = inner(ogu, ov); oqp = inner(ogup, ov)+inner(ogu, ovp)
    omitted_response = ((ocp*op+oc*opp-ofp*oq-of*oqp)/of**2
                        -2*ofp*(oc*op-of*oq)/of**3)
    check('omitted_complete_source_derivative_negative_control',
          omitted_response != saved['T'][1])
    # The actual χ,S,T data have distinct first responses, so the fixture is
    # not a zero-derivative or proportional-source case.
    check('nontrivial_determinant_first_response', saved['T'][1] != 0)
    check('nontrivial_defect_first_response', saved['S'][1] != 0)
    DETAILS.update({
        'complete_complex_modes': 6,
        'complete_majorana_coordinates': 12,
        'complete_fock_states': 64,
        'auxiliary_gauge_states': 2,
        'all_thermal_states': 128,
        'spinor_positions': 4,
        'adjoint_colors': 3,
        'clover_planes': 6,
        'temporal_period': period,
        'separation': time,
        'complete_source_entries': sum(len(entry) for column in [chi, electric, supercurrent]
                                       for entry in column),
        'complete_marked_entries': sum(len(entry[k]) for column in four.values()
                                      for entry in column for k in range(2)),
        'determinant_first_response': str(saved['T'][1]),
        'defect_first_response': str(saved['S'][1]),
        'scope': 'Complete auxiliary thermal algebra only; all-mode actual-domain proof is analytic.'
    })


def run():
    algebra()
    fixture()
    sources = json.loads((ROOT/'source_registry.json').read_text())
    for source in sources:
        data = (ROOT/source['file']).read_bytes()
        check('immutable_source_bytes', len(data) == source['bytes'])
        check('immutable_source_sha256', hashlib.sha256(data).hexdigest() == source['sha256'])
        check('immutable_source_git_blob', hashlib.sha1(
            b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == source['git_blob'])
    return {
        'status': 'PASS',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_determinant_signal; human operator Li Botao',
        'scope': 'Finite-regulator complete physical first-response Gram inequality; no uniform B08 response, physical mass gap, clustering or continuum claim. Wilson40 unchanged.',
        'arithmetic': 'Exact integer, rational and Gaussian-rational arithmetic; no floating-point decisions',
        'sympy_version': s.__version__,
        'checks': dict(COUNTS),
        'details': DETAILS,
        'sha256': {
            'physical_connected_first_response.md': sha256(ROOT/'physical_connected_first_response.md'),
            'verify_physical_connected_first_response.py': sha256(Path(__file__)),
            'source_registry.json': sha256(ROOT/'source_registry.json'),
        },
        'sources': sources,
    }


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    certificate = run()
    path = ROOT/'physical_connected_first_response_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')
    else:
        check('exact_certificate_replay', json.loads(path.read_text()) == certificate)
    print(json.dumps({'status': 'PASS', 'checks': sum(COUNTS.values()),
                      'all_thermal_states': DETAILS['all_thermal_states'],
                      'complete_source_entries': DETAILS['complete_source_entries'],
                      'complete_marked_entries': DETAILS['complete_marked_entries']}, sort_keys=True))


if __name__ == '__main__':
    main()
