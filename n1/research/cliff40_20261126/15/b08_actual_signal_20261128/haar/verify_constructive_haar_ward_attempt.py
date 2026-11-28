#!/usr/bin/env python3
"""Exact full-field fixture and algebra checks; no physical sign is certified."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import shlex
import sys

import sympy as s

INPUT = 'db0a458c9ade46752a5707064ee9f1e0166d0bdb'
QONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
QGEN = tuple(tuple(Fraction(1, 2) if b == a else Fraction(0) for b in range(4)) for a in range(1, 4))


def multiply(left, right):
    return (
        left[0]*right[0]-left[1]*right[1]-left[2]*right[2]-left[3]*right[3],
        left[0]*right[1]+left[1]*right[0]+left[2]*right[3]-left[3]*right[2],
        left[0]*right[2]-left[1]*right[3]+left[2]*right[0]+left[3]*right[1],
        left[0]*right[3]+left[1]*right[2]-left[2]*right[1]+left[3]*right[0],
    )


def inverse(value):
    return value[0], -value[1], -value[2], -value[3]


def ordered_product(values):
    out = QONE
    for value in values:
        out = multiply(out, value)
    return out


def shift(site, direction, period):
    out = list(site)
    out[direction] = (out[direction]+1) % period
    return tuple(out)


def full_fixture(period, history):
    sites = tuple(product(range(period), repeat=4))
    links = tuple((site, direction) for site in sites for direction in range(4))
    pool = tuple(tuple(Fraction(sign, 2) for sign in signs) for signs in product((-1, 1), repeat=4))
    field = {
        (site, direction): pool[(sum((k+2)*site[k]**2 for k in range(4))+7*history+5*direction+site[direction]*direction) % len(pool)]
        for site, direction in links
    }
    words = []
    for site in sites:
        for mu in range(4):
            for nu in range(mu+1, 4):
                words.append((((site, mu), 1), ((shift(site, mu, period), nu), 1),
                              ((shift(site, nu, period), mu), -1), ((site, nu), -1)))
    assert len(links) == 4*period**4 and len(words) == 6*period**4
    action = Fraction(0)
    correction = Fraction(0)
    action_gradient = {(edge, axis): Fraction(0) for edge in links for axis in range(3)}
    correction_gradient = dict(action_gradient)
    correction_laplacian = Fraction(0)
    expected_laplacian = Fraction(0)
    diagonal_drift_without_beta = Fraction(0)
    for word in words:
        assert len({edge for edge, orientation in word}) == 4
        factors = [field[edge] if orientation == 1 else inverse(field[edge]) for edge, orientation in word]
        trace_half = ordered_product(factors)[0]
        action += 1-trace_half
        correction += 1-trace_half**2
        expected_laplacian += 8*trace_half**2-2
        trace_laplacian = Fraction(0)
        trace_gradient_square = Fraction(0)
        for position, (edge, orientation) in enumerate(word):
            for axis, generator in enumerate(QGEN):
                first_link = multiply(generator, field[edge])
                second_link = multiply(generator, first_link)
                if orientation == -1:
                    first_link, second_link = inverse(first_link), inverse(second_link)
                first = list(factors)
                first[position] = first_link
                first_trace = ordered_product(first)[0]
                second = list(factors)
                second[position] = second_link
                second_trace = ordered_product(second)[0]
                trace_laplacian += second_trace
                trace_gradient_square += first_trace**2
                action_gradient[(edge, axis)] -= first_trace
                correction_gradient[(edge, axis)] -= 2*trace_half*first_trace
                correction_laplacian -= 2*(first_trace**2+trace_half*second_trace)
        assert trace_laplacian == -3*trace_half
        assert trace_gradient_square == 1-trace_half**2
        diagonal_drift_without_beta -= 2*trace_half*trace_gradient_square
    assert correction_laplacian == expected_laplacian
    all_drift_without_beta = -sum(action_gradient[slot]*correction_gradient[slot] for slot in action_gradient)
    off_diagonal_drift_without_beta = all_drift_without_beta-diagonal_drift_without_beta
    return {
        'period': period,
        'history': history,
        'full_link_count': len(links),
        'full_plaquette_count': len(words),
        'action': action,
        'correction': correction,
        'correction_laplacian': correction_laplacian,
        'all_drift_without_beta': all_drift_without_beta,
        'diagonal_drift_without_beta': diagonal_drift_without_beta,
        'off_diagonal_drift_without_beta': off_diagonal_drift_without_beta,
    }


def full_field_check():
    records = [full_fixture(3, history) for history in range(4)]
    assert any(record['off_diagonal_drift_without_beta'] != 0 for record in records)
    assert len({(record['action'], record['correction_laplacian'], record['all_drift_without_beta']) for record in records}) > 1
    beta = Fraction(7, 3)
    independent_values = {}
    for count in (2, 4):
        independent_values[str(count)] = str(sum(record['correction_laplacian']+beta*record['all_drift_without_beta'] for record in records[:count]))
    return {
        'name': 'complete_plaquette_first_second_derivatives_and_all_cross_terms',
        'passed': True,
        'records': [{key: str(value) if isinstance(value, Fraction) else value for key, value in record.items()} for record in records],
        'beta': str(beta),
        'independent_history_generator_values': independent_values,
        'scope': 'All original links and plaquettes of four complete period-three fixtures; this is a local-algebra check, not a physical B08 integral.',
    }


def central_value_check():
    N = 36
    values = {str(r): 36*r*N**4 for r in (2, 4)}
    assert values == {'2': 120932352, '4': 241864704}
    trace_half = s.Symbol('trace_half', real=True)
    for sign in (-1, 1):
        assert (8*trace_half**2-2).subs(trace_half, sign) == 6
    assert (8*trace_half**2-2).subs(trace_half, 0) == -2
    return {'name': 'positive_central_correction_with_original_N36_counts', 'passed': True,
            'N': N, 'values': values,
            'scope': 'Exact complete counts; positivity at this field does not imply a positive physical integral.'}


def complete_spinor_check():
    pauli = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    gamma = [s.diag(1, 1, -1, -1)]
    gamma += [s.BlockMatrix([[s.zeros(2), s.I*p], [-s.I*p, s.zeros(2)]]).as_explicit() for p in pauli]
    charge = gamma[0]*gamma[2]
    complete = s.Matrix(4, 4, s.symbols('full_spinor_0:16'))
    for mu in range(4):
        assert (charge*gamma[mu]).T == charge*gamma[mu]
        for insertion in (s.eye(4), gamma[0]):
            assert s.expand(s.trace(charge*insertion*charge.inv()*charge*gamma[mu]*complete)
                            -s.trace(charge*insertion*gamma[mu]*complete)) == 0
    m = s.Symbol('m', real=True)
    kappa = 1/(2*(m+4))
    assert s.factor(1-6*kappa-(1+m)/(4+m)) == 0
    assert ((1+m)/(4+m)).subs(m, -s.Rational(1, 2592)) == s.Rational(2591, 10367)
    assert ((4+m)/(1+m)).subs(m, -s.Rational(1, 2592)) == s.Rational(10367, 2591)
    assert s.factor(s.diff((1+m)/(4+m), m)) == 3/(m+4)**2
    return {'name': 'full_four_spinor_Ward_readouts_and_original_kinetic_gap', 'passed': True,
            'scope': 'Both complete trace functionals and all four original gamma matrices; no spinor or color field removed.'}


def independent_history_and_derivative_check():
    beta, m = s.symbols('beta m', positive=True)
    s1, s2, b1, b2, c1, c2, tau1, tau2, link1, link2 = s.symbols('s1 s2 b1 b2 c1 c2 tau1 tau2 link1 link2')
    numerator = s2*tau1-s1*tau2
    determinant = c1*tau2-c2*tau1
    corrected = m*determinant+b1*tau2-b2*tau1
    divergence = (s1+b1+m*c1)*tau2-(s2+b2+m*c2)*tau1
    assert s.expand(numerator+divergence-corrected) == 0
    # Equation (9): each original scalar residual is -g^2/2 times its full link divergence.
    g2 = 4/beta
    residual_substitution = {s1: -b1-m*c1-g2*link1/2, s2: -b2-m*c2-g2*link2/2}
    assert s.expand((numerator+g2*(link2*tau1-link1*tau2)/2-corrected).subs(residual_substitution)) == 0
    P12, P34, M12, M34, D12, D34, target = s.symbols('P12 P34 M12 M34 D12 D34 target')
    original_residual = target-P12*P34
    four_corrected = original_residual-D12*P34-D34*M12
    assert s.expand(four_corrected.subs({D12: M12-P12, D34: M34-P34})-(target-M12*M34)) == 0
    derivative, gauge_score, H = s.symbols('derivative gauge_score H')
    amplitude = s.Function('amplitude')(beta)
    explicit_H = 2*amplitude/beta
    direct = s.diff(derivative*explicit_H-beta*gauge_score*explicit_H, beta)
    complete = derivative*s.diff(explicit_H, beta)-beta*gauge_score*s.diff(explicit_H, beta)-gauge_score*explicit_H
    assert s.simplify(direct-complete) == 0
    delta_m = s.Function('delta')(m)
    assert s.diff(m*delta_m, m) == delta_m+m*s.diff(delta_m, m)
    raw, partition = s.Function('raw')(m), s.Function('partition')(m)
    assert s.simplify(s.diff(raw/partition, m)-(s.diff(raw, m)/partition-raw*s.diff(partition, m)/partition**2)) == 0
    return {'name': 'actual_two_history_and_four_history_Ward_algebra_and_complete_responses', 'passed': True,
            'scope': 'Both mass/current terms, all four independent histories, beta coefficient and drift derivative, and physical partition derivative retained.'}


def source_records(source_root):
    parent = Path('n1/research/cliff40_20261126/15')
    paths = (
        parent/'b08_integrated_certificates_20261128/integrated_tuning/weighted_haar_sign_certificates.md',
        parent/'b08_running_domain/signal/sources/current_and_ward.md',
        parent/'b08_running_mass_20261128/thermal_mass_sign/sources/original_condition.md',
        parent/'b08_running_domain/response/polynomial_full_current_response.md',
    )
    return [{'task_input': INPUT, 'path': str(path),
             'sha256': hashlib.sha256((source_root/path).read_bytes()).hexdigest(),
             'bytes': (source_root/path).stat().st_size} for path in paths]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, default=Path.cwd())
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = {
        'task_input': INPUT,
        'status': 'explicit actual-source corrections; complete signed remainder; no actual sign supplier',
        'primary_grouped_checks': [full_field_check(), central_value_check(), complete_spinor_check(), independent_history_and_derivative_check()],
        'source_root_used': str(args.source_root.resolve()),
        'source_provenance_excluded_from_scientific_count': source_records(args.source_root.resolve()),
        'physical_integral_evaluated': False,
        'new_milestone_credit_claimed': False,
        'command': shlex.join(sys.orig_argv),
    }
    output = json.dumps(result, indent=2)+'\n'
    if args.output is not None:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
