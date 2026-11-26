#!/usr/bin/env python3
"""Exact checks for the auxiliary thermal alignment obstruction.

This is not a Wilson gauge simulation or a finite replacement of its
physical Hilbert space. Every state of the stated auxiliary system is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent
COUNTS: dict[str, int] = {}


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] = COUNTS.get(label, 0) + 1


def exact_zero(label, expression):
    check(label, sp.cancel(sp.expand(expression)) == 0)


def matrix_equal(label, left, right):
    check(label + '_shape', left.shape == right.shape)
    for x, y in zip(left, right):
        exact_zero(label + '_entries', x - y)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fraction_text(value):
    value = sp.cancel(value)
    return str(value)


def run():
    identities = {}
    ai, bi, ei, fi, aj, bj, ej, fj = sp.symbols(
        'a_i b_i e_i f_i a_j b_j e_j f_j', real=True)
    xi, xj, ri, rj = sp.symbols('x_i x_j r_i r_j', positive=True)
    si, sj = (ri - 1/ri)/2, (rj - 1/rj)/2
    ci, cj = (xi + 1/xi)/2, (xj + 1/xj)/2
    zi, zj = (xi - 1/xi)/2, (xj - 1/xj)/2
    pair = sj*(bi*fj*ci*zj - ai*ej*zi*cj)
    pair += si*(bj*fi*cj*zi - aj*ei*zj*ci)
    plus = (xi*xj - 1/(xi*xj))/2
    minus = (xj/xi - xi/xj)/2
    expanded_pair = ((sj*(bi*fj-ai*ej)+si*(bj*fi-aj*ei))*plus
                     +(sj*(bi*fj+ai*ej)-si*(bj*fi+aj*ei))*minus)/2
    exact_zero('symbolic_full_signed_pair_identity', pair-expanded_pair)
    identities['equation_9'] = 'exact symbolic rational identity'

    a = sp.symbols('a', real=True)
    weights = sp.symbols('b_1 b_2 b_3', real=True)
    fractions = sp.symbols('eta_1 eta_2 eta_3', real=True)
    xs = sp.symbols('x_1 x_2 x_3', positive=True)
    rs = sp.symbols('r_1 r_2 r_3', positive=True)
    cs = [(x+1/x)/2 for x in xs]
    zs = [(x-1/x)/2 for x in xs]
    ss = [(r-1/r)/2 for r in rs]
    c_even = sum(b*c for b, c in zip(weights, cs))
    c_odd = a*sum(b*z for b, z in zip(weights, zs))
    derivative_even = sum(eta*b*s*z for eta, b, s, z
                          in zip(fractions, weights, ss, zs))
    derivative_odd = a*sum(eta*b*s*c for eta, b, s, c
                           in zip(fractions, weights, ss, cs))
    det = c_even*derivative_even-c_odd*derivative_odd
    positive = (1-a*a)*sum(b*z for b, z in zip(weights, zs))
    positive *= sum(eta*b*s*c for eta, b, s, c
                    in zip(fractions, weights, ss, cs))
    ordered = sum(weights[i]*weights[j]
                  *(fractions[j]*ss[j]-fractions[i]*ss[i])
                  *(xs[j]/xs[i]-xs[i]/xs[j])/2
                  for i in range(3) for j in range(i+1, 3))
    exact_zero('symbolic_three_energy_alignment_identity', det-positive-ordered)
    identities['equation_11'] = 'exact symbolic three-energy identity'

    zero2 = sp.zeros(2)
    identity2 = sp.eye(2)
    identity4 = sp.eye(4)
    charge2 = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(charge2).col_join(charge2.row_join(zero2))
    gamma0 = sp.diag(1, 1, -1, -1)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [gamma0] + [zero2.row_join(sp.I*p).col_join(
        (-sp.I*p).row_join(zero2)) for p in sigma]
    gamma5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    reflection = sp.I*gamma[0]*gamma5
    adjoint = charge*gamma0
    for mu in range(4):
        for nu in range(4):
            matrix_equal('full_clifford', gamma[mu]*gamma[nu]
                         +gamma[nu]*gamma[mu],
                         2*identity4 if mu == nu else sp.zeros(4))
    matrix_equal('charge_reflection', reflection.T*charge*reflection, charge)
    matrix_equal('charge_gamma0_reflection',
                 reflection.T*charge*gamma0*reflection, -charge*gamma0)
    matrix_equal('reflection_square', reflection*reflection, identity4)

    # Twelve original modes of the auxiliary example: 2 energies, 3 colors,
    # and both canonical spin positions. No occupation state is omitted.
    modes = []
    v_by_color = [1, 1, -2]
    amplitudes = {1: 1, 2: 8}
    electric = {1: sp.Rational(3, 4), 2: sp.Rational(1, 100)}
    for energy in [1, 2]:
        for color, v in enumerate(v_by_color):
            annihilation = amplitudes[energy]*(12*identity2).col_join(-v*identity2)
            creation = amplitudes[energy]*(v*charge2).col_join(12*charge2)
            matrix_equal('full_majorana_adjoint', creation, adjoint*annihilation)
            for spin in range(2):
                modes.append({'energy': energy, 'color': color, 'spin': spin,
                              'annihilation': annihilation[:, spin],
                              'creation': creation[:, spin]})
    check('all_modes_retained', len(modes) == 12)
    energies = [sum(mode['energy']*((state >> i) & 1)
                    for i, mode in enumerate(modes))
                for state in range(1 << len(modes))]
    check('full_state_count', len(energies) == 4096)
    check('largest_occupation_energy', max(energies) == 18)

    plus_gram = {}
    minus_gram = {}
    for energy in [1, 2]:
        plus_gram[energy] = sum((mode['annihilation']*mode['annihilation'].T
            for mode in modes if mode['energy'] == energy), sp.zeros(4))
        minus_gram[energy] = sum((mode['creation']*mode['creation'].T
            for mode in modes if mode['energy'] == energy), sp.zeros(4))
        matrix_equal('strict_full_spinor_forward_gram', plus_gram[energy],
                     amplitudes[energy]**2*sp.diag(432, 432, 6, 6))
        matrix_equal('strict_full_spinor_backward_gram', minus_gram[energy],
                     amplitudes[energy]**2*sp.diag(6, 6, 432, 432))
        for gram in [plus_gram[energy], minus_gram[energy]]:
            for size in range(1, 5):
                check('strict_spinor_principal_minors', gram[:size, :size].det() > 0)
            # The full current/ electric/ magnetic Gram is a tensor Gram,
            # with fractions (1, eta, 1-eta); its identity is exact.
            channel = sp.Matrix([1, electric[energy], 1-electric[energy]])
            joint = sp.kronecker_product(channel*channel.T, gram)
            root = sp.diag(*[sp.sqrt(gram[i, i]) for i in range(4)])
            columns = sp.kronecker_product(channel, root)
            matrix_equal('complete_three_current_gram_factorization',
                         joint, columns*columns.T)

    contact = sum((electric[j]**2*(plus_gram[j]+minus_gram[j])
                   for j in [1, 2]), sp.zeros(4))
    matrix_equal('complete_electric_anticommutator', contact,
                 sp.Rational(1245891, 5000)*identity4)

    period = 12
    common_exponent = 18*period
    partition_numerator = sum(1 << (common_exponent-period*energy)
                              for energy in energies)
    partition = sp.Rational(partition_numerator, 1 << common_exponent)
    partition_formula = (1+sp.Rational(1, 2)**12)**6
    partition_formula *= (1+sp.Rational(1, 2)**24)**6
    exact_zero('all_state_partition', partition-partition_formula)

    covariance = {}
    covariance_by_energy = {}
    direct_weight_checks = 0
    for time in range(1, period):
        full = {name: sp.zeros(4) for name in ['chi', 'electric', 'magnetic']}
        full_energy = {1: sp.zeros(4), 2: sp.zeros(4)}
        for index, mode in enumerate(modes):
            mode_energy = mode['energy']
            forward_numerator = 0
            backward_numerator = 0
            for state, state_energy in enumerate(energies):
                intermediate = state ^ (1 << index)
                intermediate_energy = energies[intermediate]
                check_exponent = ((period-time)*state_energy
                                  +time*intermediate_energy)
                term = 1 << (common_exponent-check_exponent)
                if (state >> index) & 1:
                    backward_numerator += term
                else:
                    forward_numerator += term
            forward = sp.Rational(forward_numerator, partition_numerator)
            backward = sp.Rational(backward_numerator, partition_numerator)
            q = sp.Rational(1, 2)**mode_energy
            exact_zero('full_state_forward_image', forward-q**time/(1+q**period))
            exact_zero('full_state_backward_image', backward-q**(period-time)/(1+q**period))
            direct_weight_checks += 2
            arow, brow = mode['annihilation'], mode['creation']
            term = forward*arow*brow.T+backward*brow*arow.T
            full_energy[mode_energy] += term
            for name, multiplier in [('chi', sp.Integer(1)),
                                     ('electric', electric[mode_energy]),
                                     ('magnetic', 1-electric[mode_energy])]:
                full[name] += multiplier*term
        covariance[time] = full
        covariance_by_energy[time] = full_energy
        expected = {name: sp.zeros(4) for name in full}
        for j in [1, 2]:
            q = sp.Rational(1, 2)**j
            f = q**time/(1+q**period)
            b = q**(period-time)/(1+q**period)
            matrix = (plus_gram[j]*f+minus_gram[j]*b)*adjoint
            for name, multiplier in [('chi', 1), ('electric', electric[j]),
                                     ('magnetic', 1-electric[j])]:
                expected[name] += multiplier*matrix
        for name in full:
            matrix_equal('complete_state_spinor_image_formula', full[name], expected[name])
        matrix_equal('complete_original_current_sum',
                     full['chi'], full['electric']+full['magnetic'])

    for time in range(1, period):
        for name in ['chi', 'electric', 'magnetic']:
            matrix_equal('complete_spinor_thermal_reflection',
                         covariance[period-time][name],
                         -reflection*covariance[time][name]*reflection.T)

    def trace_pair(matrix):
        return ((charge*matrix).trace(), (charge*gamma0*matrix).trace())

    def six_amplitudes(time):
        c = trace_pair(covariance[time]['chi'])
        d_electric = (covariance[time+1]['electric']
                      -covariance[time-1]['electric'])/2
        d_full = (covariance[time+1]['chi']-covariance[time-1]['chi'])/2
        tau = trace_pair(gamma0*d_electric)
        s = trace_pair(gamma0*d_full-2*gamma0*d_electric)
        d_c = trace_pair(d_full)
        exact_zero('original_S_T_chi_identity', s[0]-d_c[1]+2*tau[0])
        exact_zero('original_S_T_chi_identity', s[1]-d_c[0]+2*tau[1])
        return {'c1': c[0], 'c2': c[1], 'tau1': tau[0], 'tau2': tau[1],
                's1': s[0], 's2': s[1], 'delta': c[0]*tau[1]-c[1]*tau[0]}

    actual = six_amplitudes(4)
    reflected = six_amplitudes(8)
    for name, sign in [('c1', -1), ('c2', 1), ('tau1', -1), ('tau2', 1),
                       ('s1', -1), ('s2', 1), ('delta', -1)]:
        exact_zero('all_original_amplitude_parities', reflected[name]-sign*actual[name])
    midpoint = six_amplitudes(6)
    for name in ['c1', 'tau1', 's1', 'delta']:
        exact_zero('exact_midpoint_zeros', midpoint[name])

    exact_zero('exact_c1', actual['c1']-sp.Rational(18014236712640, 68736258049))
    exact_zero('exact_c2', actual['c2']-sp.Rational(4373903040, 15732721))
    expected_delta = -sp.Rational(245923143333739831296, 1081408370468921329)
    exact_zero('complete_negative_determinant', actual['delta']-expected_delta)
    check('strict_negative_determinant', actual['delta'] < 0)

    coefficients = []
    for j in [1, 2]:
        q = sp.Rational(1, 2)**j
        forward = q**4/(1+q**12)
        backward = q**8/(1+q**12)
        scalar_even = 852*amplitudes[j]**2*(forward+backward)
        temporal_odd = 876*amplitudes[j]**2*(forward-backward)
        coefficients.append(electric[j]*(actual['c2']*temporal_odd
                                         -actual['c1']*scalar_even))
    exact_zero('all_period_first_coefficient', coefficients[0]
               +sp.Rational(6930559093800960, 16565438189809))
    exact_zero('all_period_second_coefficient', coefficients[1]
               -sp.Rational(1033496296742191104, 22435858308483845))
    check('positive_second_coefficient', coefficients[1] > 0)
    endpoint = coefficients[0]+sp.Rational(5, 2)*coefficients[1]
    exact_zero('exact_all_period_negative_endpoint', endpoint
               +sp.Rational(327897524444986441728, 1081408370468921329))
    check('all_period_endpoint_sign', endpoint < 0)
    exact_zero('all_period_at_twelve', sp.Rational(3, 4)*endpoint-actual['delta'])

    # Controls use the same complete sources, with precisely the stated
    # changed hypothesis. They are not estimates of the Wilson theory.
    def formula_det(electric_fractions, backward_image=True):
        c1 = c2 = derivative_e1 = derivative_e2 = sp.Integer(0)
        for j in [1, 2]:
            q = sp.Rational(1, 2)**j
            f = q**4/(1+q**12)
            b = q**8/(1+q**12) if backward_image else sp.Integer(0)
            sinh = (1/q-q)/2
            c1 += 852*amplitudes[j]**2*(f-b)
            c2 += 876*amplitudes[j]**2*(f+b)
            derivative_e1 -= electric_fractions[j]*sinh*852*amplitudes[j]**2*(f+b)
            derivative_e2 -= electric_fractions[j]*sinh*876*amplitudes[j]**2*(f-b)
        return sp.cancel(c1*derivative_e1-c2*derivative_e2)

    same_fraction = formula_det({1: sp.Rational(1, 2), 2: sp.Rational(1, 2)})
    only_forward = formula_det(electric, backward_image=False)
    check('constant_fraction_positive_control', same_fraction > 0)
    check('missing_backward_image_changes_sign', only_forward > 0)
    check('reversed_time_difference_changes_sign', -actual['delta'] > 0)

    zero_fraction = sp.Rational(102275442211557, 2815219540234240)
    check('zero_fraction_strictly_between_positive_fractions',
          sp.Rational(1, 100) < zero_fraction < sp.Rational(3, 4))
    exact_zero('exact_zero_fraction_equation', coefficients[0]
               +250*zero_fraction*coefficients[1])
    zero_electric = {time: sp.Rational(3, 4)*covariance_by_energy[time][1]
                         +zero_fraction*covariance_by_energy[time][2]
                     for time in range(1, period)}
    for time in range(1, period):
        matrix_equal('zero_example_full_spinor_reflection',
                     zero_electric[period-time],
                     -reflection*zero_electric[time]*reflection.T)
    zero_derivative_electric = (zero_electric[5]-zero_electric[3])/2
    zero_tau = trace_pair(gamma0*zero_derivative_electric)
    zero_s = trace_pair(gamma0*(covariance[5]['chi']-covariance[3]['chi'])/2
                        -2*gamma0*zero_derivative_electric)
    zero_amplitudes = {'c1': actual['c1'], 'c2': actual['c2'],
                       'tau1': zero_tau[0], 'tau2': zero_tau[1],
                       's1': zero_s[0], 's2': zero_s[1],
                       'delta': actual['c1']*zero_tau[1]-actual['c2']*zero_tau[0]}
    exact_zero('full_state_original_zero_determinant', zero_amplitudes['delta'])
    zero_contact = 438*(sp.Rational(9, 16)+64*zero_fraction**2)
    exact_zero('zero_example_positive_contact_value', zero_contact-sp.Rational(
        17545762869767122216421151680931, 61917664529036606641828659200))
    check('zero_example_contact_strictly_positive', zero_contact > 0)

    # Joint equal-time source coefficients use the complete exponential,
    # whose quadratic coefficient is the antisymmetric product. Its full
    # matrix obeys the reflection law, including the CAR contact.
    equal = sp.zeros(4)
    for j in [1, 2]:
        q = sp.Rational(1, 2)**j
        equal += (plus_gram[j]/(1+q**12)
                  +minus_gram[j]*q**12/(1+q**12))*adjoint
    joint_equal = (equal-equal.T)/2
    matrix_equal('joint_source_equal_time_reflection',
                 joint_equal, reflection*joint_equal*reflection.T)

    sources = json.loads((ROOT/'source_registry.json').read_text())
    for source in sources:
        data = (ROOT/source['file']).read_bytes()
        blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        check('immutable_source_blob', blob == source['git_blob'])
        check('immutable_source_sha256', hashlib.sha256(data).hexdigest() == source['sha256'])
        check('immutable_source_bytes', len(data) == source['bytes'])

    return {
        'scope': 'Exact auxiliary thermal system and identities only; not a Wilson gauge simulation, not an interacting Wilson determinant sign certificate, and not B08 completion.',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_fixed_rate; human operator Li Botao',
        'arithmetic': 'integer full-state enumeration and exact SymPy algebra; no floating-point decisions',
        'proof_sha256': sha256(ROOT/'thermal_alignment_obstruction.md'),
        'verifier_sha256': sha256(Path(__file__)),
        'source_registry_sha256': sha256(ROOT/'source_registry.json'),
        'sympy_version': sp.__version__,
        'counts': COUNTS,
        'full_complex_mode_count': len(modes),
        'full_state_count': len(energies),
        'full_trace_image_checks': direct_weight_checks,
        'thermal_partition': fraction_text(partition),
        'six_original_amplitudes_at_N12_t4': {key: fraction_text(value)
                                              for key, value in actual.items()},
        'all_period_bracket_coefficients': [fraction_text(x) for x in coefficients],
        'all_period_bracket_upper_endpoint': fraction_text(endpoint),
        'all_period_logic': 'For N>=12, 0<12 log(2)/N<=log(2), so 2 cosh(12 log(2)/N)<=5/2. The second coefficient is positive and the rational upper endpoint is strictly negative. Thus the written analytic formula is negative for every prescribed period; finite samples are not used to infer this conclusion.',
        'symbolic_identities': identities,
        'controls': {'constant_electric_fraction': fraction_text(same_fraction),
                     'backward_image_deleted': fraction_text(only_forward),
                     'central_difference_reversed': fraction_text(-actual['delta'])},
        'full_source_zero_example': {
            'second_electric_fraction': fraction_text(zero_fraction),
            'positive_electric_contact': fraction_text(zero_contact),
            'six_original_amplitudes': {key: fraction_text(value)
                                       for key, value in zero_amplitudes.items()},
        },
        'source_pins': sources,
        'status': 'PASS',
    }


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    certificate = run()
    path = ROOT/'thermal_alignment_obstruction_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')
    else:
        if json.loads(path.read_text()) != certificate:
            raise AssertionError('certificate differs from exact replay')
    print('PASS: full 4096-state thermal trace, complete spinor/current algebra, '
          'both images, exact negative determinant and analytic all-period coefficients; '
          f'{sum(COUNTS.values())} exact checks, {len(certificate["source_pins"])} source blobs.')


if __name__ == '__main__':
    main()
