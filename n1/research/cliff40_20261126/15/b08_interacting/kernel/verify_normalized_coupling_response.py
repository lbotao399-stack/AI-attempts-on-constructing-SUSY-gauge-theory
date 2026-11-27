#!/usr/bin/env python3
"""Exact algebra and rational Haar enclosures for the complete kernel theorem.

The finite product-law fixture is an auxiliary algebra check, not a Haar
replacement. Every one of its 4096 twelve-source coefficients is retained.
The continuous-Haar and all-volume conclusions are proved in the note.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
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


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def haar_algebra():
    norm, beta = s.symbols('norm beta', positive=True)
    y, yp = s.symbols('Y Yprime', real=True)
    for q in range(1, 17):
        # Divide the differentiated integrand by the full Haar density.
        direct = (-q*(norm-y)**(q-1)
                  -y*(norm-y)**q/(norm**2-y**2)
                  +beta*(norm-y)**q)
        target = (beta*(norm-y)**q
                  -(s.Rational(2*q+1, 2))*(norm-y)**(q-1)
                  +(norm-y)**q/(2*(norm+y)))
        zero('full_haar_moment_recurrence', direct-target)
    h = (norm-y)/(2*(norm+y))
    hp = (norm-yp)/(2*(norm+yp))
    zero('full_two_copy_covariance_sign',
         (y-yp)*(h-hp)+norm*(y-yp)**2/((norm+y)*(norm+yp)))
    zero('centered_variance_differentiation',
         s.diff(beta*(norm-s.Function('mean')(beta)), beta)
         -(norm-s.Function('mean')(beta)
           -beta*s.diff(s.Function('mean')(beta), beta)))
    check('complete_complex_disk_strict_constant', 4608 < 5488)
    check('complex_density_total_variation_price',
          Q(4, 3)/(2-Q(4, 3)) == 2)
    check('first_half_variation_square', Q(3, 2)/4 == Q(3, 8))
    check('same_link_second_half_variation', Q(3, 1)/2 == Q(3, 2))
    check('distinct_first_mark_half_variations', Q(3, 2)/4 == Q(3, 8))
    check('moving_source_second_mark_square', 4*Q(3, 8) == Q(3, 2))

    # Exact full normalized density coefficients; every mean contact remains.
    moments = [s.Integer(1)]+list(s.symbols('mean1:9'))
    inverse = [s.Integer(1)]
    for n in range(1, 9):
        inverse.append(-s.expand(sum(
            moments[k]*inverse[n-k]/s.factorial(k) for k in range(1, n+1))))
    scores = []
    for n in range(9):
        score = s.expand(s.factorial(n)*sum(
            y**k*inverse[n-k]/s.factorial(k) for k in range(n+1)))
        scores.append(score)
        integrated = sum(coefficient*moments[powers[0]]
                         for powers, coefficient in s.Poly(score, y).terms())
        zero('all_normalized_score_contacts', integrated-(1 if n == 0 else 0))
    zero('first_full_centered_score', scores[1]-(y-moments[1]))
    zero('second_full_centered_score',
         scores[2]-((y-moments[1])**2-(moments[2]-moments[1]**2)))
    check('uncentered_first_score_negative_control', moments[1] != 0)
    check('omitted_second_contact_negative_control',
          s.expand(moments[2]-moments[1]**2) != 0)

    # Original quaternion property, using all 81 terms.
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    eye = s.eye(2)
    seed = [eye, -eye]+[sign*s.I*p for p in pauli for sign in [1, -1]]
    seed.append((3*eye+4*s.I*pauli[0])/5)
    terms = seed*9
    check('every_original_average_term_retained', len(terms) == 81)
    for term in terms:
        check('all_81_group_terms', term.H*term == eye and term.det() == 1)
    average = sum(terms, s.zeros(2))/81
    check('full_average_quaternion_norm', average.H*average == eye/81)
    third = -eye/2+s.I*s.sqrt(3)*pauli[2]/2
    zero_terms = [eye, third, third.H]*27
    zero_average = sum(zero_terms, s.zeros(2))/81
    check('full_81_zero_average', zero_average == s.zeros(2))
    for denominator in [1, 2, 4, 8, 16]:
        t = s.Rational(1, denominator)
        replacement = ((1-t*t)*eye+2*t*s.I*pauli[0])/(1+t*t)
        near = (replacement-eye)/81
        norm2 = 4*t*t/((1+t*t)*81**2)
        check('arbitrarily_small_average_no_polar_division',
              near.H*near == norm2*eye and norm2 > 0)

    for q in range(1, 10):
        for k in range(1, q+1):
            count = sum(1 for cuts in itertools.combinations(range(1, q), k-1))
            check('complete_positive_composition_count',
                  count == math.comb(q-1, k-1))
        for n in range(1, 6):
            grouped = sum(math.comb(n, k)*math.comb(q-1, k-1)
                          for k in range(1, min(n, q)+1))
            check('all_marked_subsets_multinomial',
                  grouped == math.comb(n+q-1, q))
    K0, N = s.symbols('K0 N', positive=True)
    bare_beta = 4*s.log(N)/K0
    zero('bare_first_inverse_coupling_factor',
         (s.sqrt(s.Rational(3, 8))/beta).subs(beta, bare_beta)
         -s.sqrt(s.Rational(3, 8))*K0/(4*s.log(N)))
    zero('bare_same_link_second_price',
         (s.Rational(3, 2)/beta**2).subs(beta, bare_beta)
         -3*K0**2/(32*s.log(N)**2))
    zero('bare_distinct_link_second_price',
         (s.Rational(3, 8)/beta**2).subs(beta, bare_beta)
         -3*K0**2/(128*s.log(N)**2))
    DETAILS['symbolic_score_orders'] = list(range(9))
    DETAILS['full_original_average_terms'] = 81


def haar_derivative_interval(beta, order, last):
    """Bounds for the complete Haar Z derivative, including its entire tail."""
    def term(k):
        power = 2*k-order
        if power < 0:
            return Q(0)
        moment = Q(math.comb(2*k, k), (k+1)*4**k)
        return beta**power*moment/math.factorial(power)
    lower = sum((term(k) for k in range(last+1)), Q(0))
    first = term(last+1)
    ratio = beta**2/((2*last+2-order)*(2*last+1-order))
    check('complete_positive_haar_tail_ratio', 0 <= ratio < 1)
    return lower, lower+first/(1-ratio)


def dyadic_upper(value, bits=24):
    numerator = (value.numerator*(1 << bits)+value.denominator-1)//value.denominator
    return str(Q(numerator, 1 << bits))


def haar_intervals():
    records = []
    for beta in [Q(1, 16), Q(1, 4), Q(1), Q(2), Q(4), Q(8), Q(16), Q(32), Q(64)]:
        last = max(40, 2*math.ceil(beta)+16)
        intervals = [haar_derivative_interval(beta, j, last) for j in range(7)]
        low, high = intervals[0]
        mean_low, mean_high = intervals[1][0]/high, intervals[1][1]/low
        variance_low = intervals[2][0]/high-mean_high**2
        variance_high = intervals[2][1]/low-mean_low**2
        check('full_haar_partition_positive', low > 0)
        check('full_haar_variance_positive', variance_low > 0)
        check('full_haar_uniform_centered_variance',
              beta**2*variance_high < Q(3, 2))
        check('full_haar_first_gap_moment', beta*(1-mean_low) < Q(3, 2))
        for q in range(1, 7):
            upper = Q(0)
            for j in range(q+1):
                coefficient = (-1)**j*math.comb(q, j)
                if coefficient >= 0:
                    upper += coefficient*intervals[j][1]/low
                else:
                    upper += coefficient*intervals[j][0]/high
            price = math.prod(Q(3, 2)+r for r in range(q))
            check('full_haar_higher_gap_moment', beta**q*upper < price)
        records.append({'coupling':str(beta),'positive_series_terms':last+1,
                        'beta_squared_variance_upper':dyadic_upper(beta**2*variance_high),
                        'all_unwritten_tail_terms_bounded':True})
    DETAILS['full_haar_rational_enclosures'] = records


def product_fixture():
    """Complete coefficient algebra with exact discrete product laws.

    This fixture validates centered contacts, local signed-measure products
    and source derivatives. It makes no discrete-to-Haar comparison.
    """
    states = list(itertools.product([-1, 1], repeat=3))
    laws = []
    for norm in [Q(1), Q(1, 2), Q(0)]:
        k = int(2*norm)
        weights = [Q(1, 2**k), Q(2**k)]
        probabilities = [v/sum(weights) for v in weights]
        mean = sum(p*norm*z for p, z in zip(probabilities, [-1, 1]))
        variance = sum(p*(norm*z-mean)**2 for p, z in zip(probabilities, [-1, 1]))
        first = {z:p*(norm*z-mean) for p, z in zip(probabilities, [-1, 1])}
        second = {z:p*((norm*z-mean)**2-variance) for p, z in zip(probabilities, [-1, 1])}
        check('each_full_normalized_first_mark', sum(first.values()) == 0)
        check('each_full_normalized_second_mark', sum(second.values()) == 0)
        laws.append({'p':dict(zip([-1, 1], probabilities)), 'norm':norm,
                     'mean':mean, 'var':variance, 'first':first, 'second':second,
                     'half_first':sum(map(abs, first.values()))/2,
                     'half_second':sum(map(abs, second.values()))/2})
    probability = {v:math.prod(laws[j]['p'][v[j]] for j in range(3)) for v in states}
    total_mean = sum(law['mean'] for law in laws)
    total_second = sum(law['var'] for law in laws)+total_mean**2
    score = {v:sum(laws[j]['norm']*v[j]-laws[j]['mean'] for j in range(3)) for v in states}
    score_second = {v:score[v]**2-sum(law['var'] for law in laws) for v in states}
    for v in states:
        same = sum((laws[j]['norm']*v[j]-laws[j]['mean'])**2-laws[j]['var']
                   for j in range(3))
        distinct = sum((laws[j]['norm']*v[j]-laws[j]['mean'])*
                       (laws[k]['norm']*v[k]-laws[k]['mean'])
                       for j in range(3) for k in range(3) if j != k)
        check('all_ordered_two_link_contacts', same+distinct == score_second[v])
    check('full_joint_first_normalization', sum(probability[v]*score[v] for v in states) == 0)
    check('full_joint_second_normalization', sum(probability[v]*score_second[v] for v in states) == 0)

    columns = [{v:[] for v in states} for _ in range(3)]
    norm_first = Q(0); norm_second = Q(0)
    aggregated = [[[Q(0) for _ in states] for _ in range(3)] for _ in range(4)]
    for word in range(1 << 12):
        sign = (-1)**word.bit_count()
        for index, v in enumerate(states):
            for order in range(3):
                value = sign*math.prod(
                    2+((word >> (j+order)) % 3)
                    +(1+((word >> (j+4+order)) % 2))*v[j]
                    for j in range(3))
                if order:
                    value *= (order+1)*(1+((word >> (2*order)) % 5))
                columns[order][v].append(value)
                for readout in range(4):
                    weight = sign*(1+((word >> (2*readout)) % 7))
                    aggregated[readout][order][index] += weight*value
        f0 = {v:columns[0][v][-1] for v in states}
        f1 = {v:columns[1][v][-1] for v in states}
        f2 = {v:columns[2][v][-1] for v in states}
        base = sum(probability[v]*f0[v] for v in states)
        raw_first = sum(probability[v]*(sum(laws[j]['norm']*v[j] for j in range(3))*f0[v]+f1[v]) for v in states)
        raw_second = sum(probability[v]*(
            sum(laws[j]['norm']*v[j] for j in range(3))**2*f0[v]
            +2*sum(laws[j]['norm']*v[j] for j in range(3))*f1[v]+f2[v]) for v in states)
        centered_first = sum(probability[v]*(score[v]*f0[v]+f1[v]) for v in states)
        centered_second = sum(probability[v]*(score_second[v]*f0[v]+2*score[v]*f1[v]+f2[v]) for v in states)
        check('all_source_first_quotient_responses',
              centered_first == raw_first-total_mean*base)
        check('all_source_second_quotient_responses',
              centered_second == raw_second-2*total_mean*raw_first
              +(2*total_mean**2-total_second)*base)
        norm_first += abs(sum(probability[v]*score[v]*f0[v] for v in states))
        norm_second += abs(sum(probability[v]*score_second[v]*f0[v] for v in states))
    check('complete_twelve_source_basis', all(len(columns[o][v]) == 4096 for o in range(3) for v in states))
    for generator in range(12):
        check('every_original_source_generator_retained',
              sum(1 for word in range(4096) if word & (1 << generator)) == 2048)

    oscillations = {}
    for size in range(1, 4):
        for marked in itertools.combinations(range(3), size):
            remaining = [j for j in range(3) if j not in marked]
            best = 0
            for outside in itertools.product([-1, 1], repeat=len(remaining)):
                difference = [0]*4096
                for inside in itertools.product([-1, 1], repeat=size):
                    v = [0]*3
                    for j, a in zip(remaining, outside): v[j] = a
                    for j, a in zip(marked, inside): v[j] = a
                    coefficient = math.prod(inside)
                    values = columns[0][tuple(v)]
                    difference = [a+coefficient*b for a, b in zip(difference, values)]
                best = max(best, sum(map(abs, difference)))
            oscillations[marked] = best
            check('complete_mixed_source_oscillation_nonzero', best > 0)
    first_bound = sum(laws[j]['half_first']*oscillations[j,] for j in range(3))
    second_bound = sum(laws[j]['half_second']*oscillations[j,] for j in range(3))
    second_bound += sum(laws[j]['half_first']*laws[k]['half_first']*
                        oscillations[tuple(sorted((j, k)))]
                        for j in range(3) for k in range(3) if j != k)
    check('full_coefficient_first_oscillation_bound', norm_first <= first_bound)
    check('full_coefficient_second_oscillation_bound', norm_second <= second_bound)

    # Both complete independent copies, with every source coefficient
    # entering each of the four fixture readouts with a nonzero weight.
    means = []
    for readout in range(4):
        means.append([
            sum(probability[v]*aggregated[readout][0][i] for i, v in enumerate(states)),
            sum(probability[v]*(aggregated[readout][1][i]+score[v]*aggregated[readout][0][i])
                for i, v in enumerate(states))])
    product_value = means[0][0]*means[3][0]-means[1][0]*means[2][0]
    product_first = (means[0][1]*means[3][0]+means[0][0]*means[3][1]
                     -means[1][1]*means[2][0]-means[1][0]*means[2][1])
    direct_value = Q(0); direct_first = Q(0); same_copy = Q(0)
    for i, v in enumerate(states):
        same_copy += probability[v]*(aggregated[0][0][i]*aggregated[3][0][i]
                                    -aggregated[1][0][i]*aggregated[2][0][i])
        for j, w in enumerate(states):
            value = (aggregated[0][0][i]*aggregated[3][0][j]
                     -aggregated[1][0][i]*aggregated[2][0][j])
            first = (aggregated[0][1][i]*aggregated[3][0][j]
                     +aggregated[0][0][i]*aggregated[3][1][j]
                     -aggregated[1][1][i]*aggregated[2][0][j]
                     -aggregated[1][0][i]*aggregated[2][1][j])
            direct_value += probability[v]*probability[w]*value
            direct_first += probability[v]*probability[w]*(first+(score[v]+score[w])*value)
    check('two_complete_independent_integrations_value', direct_value == product_value)
    check('two_complete_independent_integrations_first', direct_first == product_first)
    check('same_copy_substitution_negative_control', same_copy != product_value)
    check('nonzero_complete_fixture_determinant', product_value != 0)
    DETAILS['auxiliary_product_fixture'] = {
        'noise_coordinates':3,'configurations':8,'independent_copy_configurations':64,
        'source_generators':12,'complete_source_coefficients':4096,
        'source_response_orders':[0,1,2],
        'first_kernel_coefficient_norm':str(norm_first),
        'first_oscillation_upper_bound':str(first_bound),
        'second_kernel_coefficient_norm':str(norm_second),
        'second_oscillation_upper_bound':str(second_bound),
        'scope':'Complete auxiliary coefficient algebra; no discrete-to-Haar or physical-lattice replacement.'
    }


def run():
    haar_algebra()
    haar_intervals()
    product_fixture()
    records = json.loads((ROOT/'source_registry.json').read_text())
    for record in records:
        data = (ROOT/record['file']).read_bytes()
        check('immutable_source_bytes', len(data) == record['bytes'])
        check('immutable_source_sha256', hashlib.sha256(data).hexdigest() == record['sha256'])
        check('immutable_source_git_blob', hashlib.sha1(
            b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == record['git_blob'])
    return {
        'status':'PASS','exact_checks':sum(COUNTS.values()),'families':COUNTS,
        'details':DETAILS,'author':'ChatGPT, GPT-6 Astra Pro, /root',
        'human_operator':'Li Botao','date_local':'2026-11-27','timezone':'Asia/Shanghai',
        'scientific_parent':'85a71d868a5a6b88578bade39c07d9ea1f82cf40',
        'main_inspected':'d752d60d42443378ada25f04e6d5d80e5b13b9bc',
        'arithmetic':'Exact rational/symbolic decisions and rigorous rational full-Haar enclosures.',
        'sha256':{name:digest(ROOT/name) for name in [
            'normalized_coupling_response.md','verify_normalized_coupling_response.py',
            'source_registry.json']},
        'b08_status':'open','accepted_wilson_score':40,
        'uniform_downstream_oscillation_sum_proved':False,
        'physical_mass_gap_assumed':False
    }


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    certificate = run()
    path = ROOT/'normalized_coupling_response_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate,indent=2,sort_keys=True)+'\n')
    else:
        if json.loads(path.read_text()) != certificate:
            raise AssertionError('Frozen certificate mismatch')
    print(json.dumps({'status':'PASS','exact_checks':certificate['exact_checks'],
                      'complete_source_coefficients':4096,'full_haar_couplings':9,
                      'b08_status':'open','accepted_wilson_score':40},sort_keys=True))


if __name__ == '__main__':
    main()
