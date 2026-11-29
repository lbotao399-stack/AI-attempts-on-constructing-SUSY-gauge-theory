#!/usr/bin/env python3
"""Exact algebra and complete finite fixtures for the physical Wronskian note.

No floating-point decisions, source modification, or Wilson sign claim is
inferred from a fixture. The analytic full-source proof is in the note.
"""
from __future__ import annotations

import argparse
import hashlib
import json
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
    for a, b in zip(left, right):
        exact_zero(label + '_entries', a-b)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trace_pair(charge, gamma0, covariance):
    return ((charge*covariance).trace(),
            (charge*gamma0*covariance).trace())


def run():
    zero2, identity4 = sp.zeros(2), sp.eye(4)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    gamma0 = sp.diag(1, 1, -1, -1)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [gamma0] + [zero2.row_join(sp.I*p).col_join(
        (-sp.I*p).row_join(zero2)) for p in sigma]
    coherent_reflection = -charge*gamma0
    matrix_equal('coherent_reflection_real', coherent_reflection.conjugate(),
                 coherent_reflection)
    matrix_equal('coherent_reflection_symmetric', coherent_reflection.T,
                 coherent_reflection)
    matrix_equal('coherent_reflection_square', coherent_reflection**2, identity4)
    matrix_equal('coherent_reflection_gamma0',
                 coherent_reflection*gamma0*coherent_reflection, -gamma0)
    matrix_equal('readout_c2_positive_sign',
                 charge*gamma0*coherent_reflection, -identity4)
    matrix_equal('readout_c1_sign', charge*coherent_reflection, gamma0)
    for mu in range(4):
        for nu in range(mu+1, 4):
            bivector = gamma[mu]*gamma[nu]
            matrix_equal('complete_six_plane_coherent_adjoint',
                         (-1 if mu == 0 else 1)*bivector.conjugate()
                         *coherent_reflection,
                         coherent_reflection*bivector)

    # Exact words in based oriented steps: no linearized curvature is used.
    def inverse(path):
        return tuple((axis, -sign) for axis, sign in reversed(path))

    reflected_leaf_permutations = {}
    for mu in range(4):
        for nu in range(mu+1, 4):
            p, q = (mu, 1), (nu, 1)
            n, r = (mu, -1), (nu, -1)
            leaves = [(p, q, n, r), (q, n, r, p),
                      (n, r, p, q), (r, p, q, n)]
            reflected = [tuple((axis, -sign if axis == 0 else sign)
                               for axis, sign in leaf) for leaf in leaves]
            targets = [inverse(leaf) for leaf in leaves] if mu == 0 else leaves
            permutation = [targets.index(leaf) for leaf in reflected]
            for leaf in reflected:
                check('all_clover_leaf_reflection_words', leaf in targets)
            check('clover_reflection_is_permutation', sorted(permutation) == list(range(4)))
            reflected_leaf_permutations[f'{mu}{nu}'] = permutation

    # Direct finite Grassmann Gaussian inverse versus the complete Fock trace.
    annihilation = sp.Matrix([[0, 1], [0, 0]])
    creation = annihilation.T
    b, q = sp.Rational(4), sp.Rational(1, 4)
    transfer = sp.diag(b, q)
    odd_order_results = []
    for period in [3, 4, 5]:
        gaussian = b*sp.eye(period)
        for time in range(period-1):
            gaussian[time, time+1] = -q
        gaussian[period-1, 0] = q
        covariance = gaussian.inv()
        exact_zero('complete_gaussian_partition', gaussian.det()-b**period-q**period)
        for time in range(1, period):
            complete_trace = -(creation*transfer**time*annihilation
                               *transfer**(period-time)).trace()
            complete_trace /= b*(transfer**period).trace()
            exact_zero('odd_order_gaussian_fock_identity',
                       covariance[time, 0]-complete_trace)
            exact_zero('odd_order_exact_image', covariance[time, 0]
                       +q**(period-time)*b**(time-1)/(b**period+q**period))
            check('odd_order_sign_is_negative', covariance[time, 0] < 0)
            odd_order_results.append({'period': period, 'time': time,
                                      'value': str(covariance[time, 0])})

    # Equation (15) as an identity of rational exponential variables.
    ai, bi, aj, bj = sp.symbols('a_i b_i a_j b_j', real=True)
    x, y, r, s = sp.symbols('x y r s', positive=True)
    hi, hj = (x-1/x)/2, (y-1/y)/2
    ci, cj = (x+1/x)/2, (y+1/y)/2
    si, sj = (r-1/r)/2, (s-1/s)/2
    plus, difference = (x*y-1/(x*y))/2, (y/x-x/y)/2
    pair = sj*(bi*bj*ci*hj-ai*aj*hi*cj)
    pair += si*(bi*bj*cj*hi-ai*aj*hj*ci)
    decomposed = ((bi*bj-ai*aj)*(si+sj)*plus
                  +(bi*bj+ai*aj)*(sj-si)*difference)/2
    exact_zero('complete_discrete_pair_identity', pair-decomposed)
    lower = bi*bj*(sj-si)*difference
    exact_zero('distinct_energy_lower_bound_identity', pair-lower
               -(bi*bj-ai*aj)*(sj*hi*cj+si*ci*hj))
    center_variable = sp.symbols('center_variable', positive=True)
    forward_cosh = (center_variable/r+r/center_variable)/2
    backward_cosh = (center_variable*r+1/(center_variable*r))/2
    exact_zero('centered_difference_cosh', (forward_cosh-backward_cosh)/2
               +si*(center_variable-1/center_variable)/2)
    forward_sinh = (center_variable/r-r/center_variable)/2
    backward_sinh = (center_variable*r-1/(center_variable*r))/2
    exact_zero('centered_difference_sinh', (forward_sinh-backward_sinh)/2
               +si*(center_variable+1/center_variable)/2)

    # Exact equality and strictness controls use all stated energies.
    controls = {}
    for name, substitutions, expected in [
        ('one_positive_energy_saturated', {bi: 3, ai: 3, r: 2, x: 4}, 0),
        ('one_positive_energy_strict_cone', {bi: 3, ai: 2, r: 2, x: 4}, 1),
    ]:
        value = sp.cancel(((bi**2-ai**2)*si*hi*ci).subs(substitutions))
        check(name, value == 0 if expected == 0 else value > 0)
        controls[name] = str(value)
    for name, substitutions in [
        ('two_distinct_saturated_energies',
         {ai: 3, bi: 3, aj: 2, bj: 2, r: 2, s: 4, x: 4, y: 16}),
        ('zero_and_positive_energy',
         {ai: 0, bi: 3, aj: 2, bj: 2, r: 1, s: 4, x: 1, y: 16}),
        ('opposite_saturated_energies',
         {ai: 3, bi: 3, aj: -2, bj: 2, r: 2, s: 4, x: 4, y: 16}),
    ]:
        value = sp.cancel(pair.subs(substitutions))
        bound = sp.cancel(lower.subs(substitutions))
        check(name, value >= bound > 0)
        controls[name] = {'value': str(value), 'lower_bound': str(bound)}

    # Equations (18), preserving the actual centered-difference variables.
    c1, c2, dc1, dc2, tau1, tau2 = sp.symbols(
        'c1 c2 partial_c1 partial_c2 tau1 tau2', real=True)
    numerator = (dc1-2*tau2)*tau1-(dc2-2*tau1)*tau2
    determinant = c1*tau2-c2*tau1
    wronskian = c1*dc1-c2*dc2
    exact_zero('ward_zero_first_identity', c1*numerator+dc2*determinant-tau1*wronskian)
    exact_zero('ward_zero_second_identity', c2*numerator+dc1*determinant-tau2*wronskian)
    s1, s2 = dc2-2*tau1, dc1-2*tau2
    exact_zero('exact_current_mixing_identity',
               2*determinant-wronskian+c1*s2-c2*s1)
    m, A, ward_mass = sp.symbols('m A ward_mass', real=True)
    original_b1, original_b2 = -s1-m*c1, -s2-m*c2
    exact_zero('exact_mass_independent_ward_defect',
               2*determinant-wronskian-c1*original_b2+c2*original_b1)
    dc1_from_independent_ward = (2-A)*tau2-ward_mass*c2
    dc2_from_independent_ward = (2-A)*tau1-ward_mass*c1
    exact_zero('independent_current_mixing_relation',
               (2-A)*determinant-c1*dc1_from_independent_ward
               +c2*dc2_from_independent_ward)

    # Ordered-reference algebra in its original H0,U0,w,w' notation.
    z, H0, U0, sum_w, sum_w_prime = sp.symbols('z H0 U0 sum_w sum_w_prime', real=True)
    ref_c1, ref_c2 = -12*z*H0, 36*U0+48*sum_w
    ref_dc1, ref_dc2 = 12*z*U0, -36*z*z*H0+48*sum_w_prime
    exact_zero('complete_reference_wronskian', ref_c1*ref_dc1-ref_c2*ref_dc2
               -z*z*H0*(1152*U0+1728*sum_w)+48*ref_c2*sum_w_prime)

    # The entire existing twelve-mode / 4096-state auxiliary counterexample.
    # Its original physical-model caveat is unchanged. This verifies that
    # a determinant zero with strict Wronskian is not a Ward-numerator zero.
    modes = []
    amplitudes = {1: 1, 2: 8}
    for energy in [1, 2]:
        for color, color_value in enumerate([1, 1, -2]):
            full_annihilation = amplitudes[energy]*(12*sp.eye(2)).col_join(
                -color_value*sp.eye(2))
            full_creation = amplitudes[energy]*(color_value*epsilon).col_join(12*epsilon)
            for spin in range(2):
                modes.append({'energy': energy, 'color': color, 'spin': spin,
                              'annihilation': full_annihilation[:, spin],
                              'creation': full_creation[:, spin]})
    check('all_auxiliary_complex_modes_retained', len(modes) == 12)
    energies = [sum(mode['energy']*((state >> index) & 1)
                    for index, mode in enumerate(modes)) for state in range(1 << 12)]
    check('all_auxiliary_occupation_states_retained', len(energies) == 4096)
    period = 12
    common_exponent = period*max(energies)
    partition_numerator = sum(1 << (common_exponent-period*energy) for energy in energies)
    partition = sp.Rational(partition_numerator, 1 << common_exponent)
    exact_zero('complete_auxiliary_partition', partition
               -(1+sp.Rational(1, 2)**12)**6*(1+sp.Rational(1, 2)**24)**6)
    zero_fraction = sp.Rational(102275442211557, 2815219540234240)
    electric_fraction = {1: sp.Rational(3, 4), 2: zero_fraction}
    full_covariance = {}
    electric_covariance = {}
    full_state_weight_terms = 0
    for time in [3, 4, 5]:
        full_covariance[time] = sp.zeros(4)
        electric_covariance[time] = sp.zeros(4)
        for index, mode in enumerate(modes):
            forward_numerator = backward_numerator = 0
            for state, energy in enumerate(energies):
                intermediate = state ^ (1 << index)
                exponent = (period-time)*energy+time*energies[intermediate]
                term = 1 << (common_exponent-exponent)
                if (state >> index) & 1:
                    backward_numerator += term
                else:
                    forward_numerator += term
                full_state_weight_terms += 1
            forward = sp.Rational(forward_numerator, partition_numerator)
            backward = sp.Rational(backward_numerator, partition_numerator)
            q_mode = sp.Rational(1, 2)**mode['energy']
            exact_zero('complete_state_forward_image', forward
                       -q_mode**time/(1+q_mode**period))
            exact_zero('complete_state_backward_image', backward
                       -q_mode**(period-time)/(1+q_mode**period))
            term = forward*mode['annihilation']*mode['creation'].T
            term += backward*mode['creation']*mode['annihilation'].T
            full_covariance[time] += term
            electric_covariance[time] += electric_fraction[mode['energy']]*term
    actual_c1, actual_c2 = trace_pair(charge, gamma0, full_covariance[4])
    derivative_full = (full_covariance[5]-full_covariance[3])/2
    derivative_electric = (electric_covariance[5]-electric_covariance[3])/2
    actual_dc1, actual_dc2 = trace_pair(charge, gamma0, derivative_full)
    actual_tau1, actual_tau2 = trace_pair(charge, gamma0, gamma0*derivative_electric)
    actual_s1, actual_s2 = trace_pair(charge, gamma0,
                                    gamma0*derivative_full-2*gamma0*derivative_electric)
    actual_delta = sp.cancel(actual_c1*actual_tau2-actual_c2*actual_tau1)
    actual_numerator = sp.cancel(actual_s2*actual_tau1-actual_s1*actual_tau2)
    actual_wronskian = sp.cancel(actual_c1*actual_dc1-actual_c2*actual_dc2)
    exact_zero('original_complete_auxiliary_zero_determinant', actual_delta)
    check('complete_auxiliary_wronskian_strict', actual_wronskian > 0)
    check('complete_auxiliary_electric_response_nonzero', actual_tau2 != 0)
    check('complete_auxiliary_numerator_nonzero', actual_numerator != 0)
    exact_zero('complete_auxiliary_ward_zero_reduction',
               actual_c2*actual_numerator-actual_tau2*actual_wronskian)
    exact_zero('original_complete_auxiliary_c1',
               actual_c1-sp.Rational(18014236712640, 68736258049))
    exact_zero('original_complete_auxiliary_c2', actual_c2-sp.Rational(4373903040, 15732721))

    sources = json.loads((ROOT/'source_registry.json').read_text())
    for source in sources:
        data = (ROOT/source['file']).read_bytes()
        blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        check('immutable_source_blob', blob == source['git_blob'])
        check('immutable_source_sha256', hashlib.sha256(data).hexdigest() == source['sha256'])
        check('immutable_source_bytes', len(data) == source['bytes'])

    return {
        'status': 'PASS',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_determinant_signal; human operator Li Botao',
        'scope': 'Exact complete-source Clifford/word algebra, odd-order Gaussian/Fock comparison, Wronskian identities, and a complete auxiliary thermal fixture. Not a Wilson trajectory determinant-margin certificate; B08 open; Wilson40 unchanged.',
        'arithmetic': 'SymPy exact integers and rationals; no floating-point sign decisions',
        'sympy_version': sp.__version__,
        'proof_sha256': sha256(ROOT/'physical_current_discrete_wronskian.md'),
        'verifier_sha256': sha256(Path(__file__)),
        'source_registry_sha256': sha256(ROOT/'source_registry.json'),
        'counts': COUNTS,
        'clover_reflected_leaf_permutations': reflected_leaf_permutations,
        'direct_odd_order_results': odd_order_results,
        'strictness_and_equality_controls': controls,
        'full_auxiliary_complex_modes': len(modes),
        'full_auxiliary_occupation_states': len(energies),
        'full_state_weight_terms': full_state_weight_terms,
        'full_auxiliary_partition': str(partition),
        'full_auxiliary_at_exact_determinant_zero': {
            'electric_fraction_at_second_energy': str(zero_fraction),
            'c1': str(actual_c1), 'c2': str(actual_c2),
            'partial_c1': str(actual_dc1), 'partial_c2': str(actual_dc2),
            'tau1': str(actual_tau1), 'tau2': str(actual_tau2),
            's1': str(actual_s1), 's2': str(actual_s2),
            'determinant': str(actual_delta),
            'ward_numerator': str(actual_numerator),
            'discrete_wronskian': str(actual_wronskian),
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
    path = ROOT/'physical_current_discrete_wronskian_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')
    else:
        check('certificate_exact_replay', json.loads(path.read_text()) == certificate)
    print(json.dumps({'status': 'PASS', 'checks': sum(COUNTS.values()),
                      'full_state_weight_terms': certificate['full_state_weight_terms'],
                      'auxiliary_discrete_wronskian': certificate[
                          'full_auxiliary_at_exact_determinant_zero']['discrete_wronskian'],
                      'auxiliary_ward_numerator': certificate[
                          'full_auxiliary_at_exact_determinant_zero']['ward_numerator']},
                     sort_keys=True))


if __name__ == '__main__':
    main()
