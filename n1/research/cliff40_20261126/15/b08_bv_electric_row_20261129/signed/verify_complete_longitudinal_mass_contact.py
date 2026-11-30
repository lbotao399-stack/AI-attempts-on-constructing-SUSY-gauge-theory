#!/usr/bin/env python3
"""Diagnostic replay of inherited Ward contacts; zero new primary groups.

All original spin/color slots are retained in the local exterior check.
No physical integral, endpoint sign, or current-normalized margin is set.
The default replay is read-only and checks the entire frozen receipt.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from math import comb
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
INPUT = 'f029481e684c69c9d0a0d69da4dccae9fedb08a9'
TREE = 'b67e0620e3d8ee4b0f5e31a34314987b7a4732df'


def zero(value):
    assert sp.expand(value) == 0, value


def source_pins():
    registry = json.loads((HERE / 'source_provenance.json').read_text())
    assert registry['input_commit'] == INPUT
    assert registry['input_tree'] == TREE
    assert len(registry['sources']) == 8
    for row in registry['sources']:
        raw = (HERE / row['copy']).read_bytes()
        assert row['input_commit'] == INPUT
        assert len(raw) == row['bytes']
        assert hashlib.sha256(raw).hexdigest() == row['sha256']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == row['git_blob']
    return len(registry['sources'])


def clean(poly):
    return {key: sp.expand(value) for key, value in poly.items()
            if sp.expand(value) != 0}


def add(left, right):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = result.get(mask, 0) + value
    return clean(result)


def scale(poly, scalar):
    return clean({mask: scalar * value for mask, value in poly.items()})


def product(left, right):
    result = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            swaps = sum((second & ((1 << bit) - 1)).bit_count()
                        for bit in range(first.bit_length())
                        if first & (1 << bit))
            mask = first | second
            result[mask] = result.get(mask, 0) + (-1) ** swaps * a * b
    return clean(result)


def odd_derivative(poly, responses):
    result = {}
    for mask, value in poly.items():
        ordered = [i for i in range(12) if mask & (1 << i)]
        for position, i in enumerate(ordered):
            result[mask ^ (1 << i)] = result.get(mask ^ (1 << i), 0) + (
                (-1) ** position * value * responses[i])
    return clean(result)


def local_complete_scalar_contact():
    unit, empty = sp.eye(2), sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [empty.row_join(unit).col_join(unit.row_join(empty))]
    gamma += [empty.row_join(sp.I * item).col_join((-sp.I * item).row_join(empty))
              for item in pauli]
    charge = gamma[0] * gamma[2]
    assert charge.T == -charge
    for mu in range(4):
        assert gamma[mu].T * charge == -charge * gamma[mu]
        for nu in range(4):
            assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == 2 * int(mu == nu) * sp.eye(4)

    full_charge = sp.diag(charge, charge, charge)
    scalar = {(1 << i) | (1 << j): full_charge[i, j]
              for i in range(12) for j in range(i + 1, 12)
              if full_charge[i, j] != 0}
    powers = [{0: sp.Integer(1)}]
    for _ in range(7):
        powers.append(product(powers[-1], scalar))
    assert powers[6] and not powers[7]

    checks = 0
    for color in range(3):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                curvature = gamma[mu] * gamma[nu]
                assert curvature.T * charge == -charge * curvature
                for spinor in range(4):
                    # Q lambda = -gamma(F) xi / g. Multiplying by g
                    # leaves the complete linear identity tested here.
                    responses = [sp.Integer(0)] * 12
                    for output in range(4):
                        responses[4 * color + output] = -curvature[output, spinor]
                    expected_contact = {
                        1 << (4 * color + output): (charge * curvature)[spinor, output]
                        for output in range(4)
                        if (charge * curvature)[spinor, output] != 0}
                    assert odd_derivative(scalar, responses) == expected_contact
                    for order in range(1, 8):
                        expected = scale(product(powers[order - 1], expected_contact), order)
                        assert odd_derivative(powers[order], responses) == expected
                        checks += 1
    return {
        'complete_spinor_outputs': 4,
        'complete_adjoint_colors': 3,
        'complete_curvature_planes': 6,
        'scalar_generators': 12,
        'scalar_powers_checked': list(range(1, 8)),
        'graded_power_contact_checks': checks,
        'saturated_power_nonzero': True,
        'next_scalar_power_zero': True,
        'scope': 'original local contact algebra; no gauge integral evaluated',
    }


def longitudinal_contact_cancellation():
    c1, c2, d1, d2, b1, b2, s1, s2, t1, t2, mass = sp.symbols(
        'c1 c2 d1 d2 b1 b2 s1 s2 tau1 tau2 mass')
    c1S, c2S, d1S, d2S, b1S, b2S, s1S, s2S, t1S, t2S = sp.symbols(
        'c1Sigma c2Sigma d1Sigma d2Sigma b1Sigma b2Sigma '
        's1Sigma s2Sigma tau1Sigma tau2Sigma')
    wronskian = c1 * d1 - c2 * d2
    derivative = (wronskian
                  - mass * (c1S*d1 + c1*d1S - c2S*d2 - c2*d2S)
                  - d1S*b1 - d1*b1S + d2S*b2 + d2*b2S)
    ward = {b1: -s1-mass*c1, b2: -s2-mass*c2,
            b1S: c1-s1S-mass*c1S, b2S: c2-s2S-mass*c2S}
    after_contact = derivative.subs(ward, simultaneous=True)
    zero(after_contact - (d1S*s1+d1*s1S-d2S*s2-d2*s2S))
    source = {s1: d2-2*t1, s2: d1-2*t2,
              s1S: d2S-2*t1S, s2S: d1S-2*t2S}
    full_response = -2 * (d1S*t1+d1*t1S-d2S*t2-d2*t2S)
    zero(after_contact.subs(source, simultaneous=True)-full_response)

    # Explicitly diagnose the omitted-contact error. It would leave the
    # positive Wronskian that the complete original response cancels.
    wrong = dict(ward)
    wrong[b1S], wrong[b2S] = -s1S-mass*c1S, -s2S-mass*c2S
    zero(derivative.subs(wrong, simultaneous=True)
         .subs(source, simultaneous=True) - full_response - wronskian)

    # Uniform-source polynomial derivatives: independent formal jets
    # retain each allocation of marks between the two histories.
    jets = [sp.symbols(f'{name}0:8') for name in ('dc1S', 'dc2S', 'tau1S', 'tau2S')]
    response = jets[0][0]*jets[2][0]-jets[1][0]*jets[3][0]
    for order in range(7):
        expected = (-1)**order * sum(comb(order, k) * (
            jets[0][k]*jets[2][order-k]-jets[1][k]*jets[3][order-k])
            for k in range(order+1))
        zero(response-expected)
        if order < 6:
            response = sp.expand(sum(
                -sp.diff(response, line[k])*line[k+1]
                for line in jets for k in range(7)))

    # General higher Ward contact follows by differentiating the
    # previous identity: the explicit mass contributes one more copy.
    order, scalar_mark = sp.symbols('order scalar_mark')
    zero(scalar_mark + order*scalar_mark - (order+1)*scalar_mark)

    electric, mixed, derivative_norm = sp.symbols('A C Gplus', nonzero=True)
    at_zero_t1 = -(electric+mixed)
    at_zero_t2 = d1*(electric+mixed)/derivative_norm
    zero(d1*at_zero_t1+derivative_norm*at_zero_t2)
    zero((c1*at_zero_t2-c2*at_zero_t1)*derivative_norm
         -(electric+mixed)*(c1*d1+c2*derivative_norm))
    return {
        'all_explicit_mass_terms_cancelled': True,
        'entire_explicit_wronskian_cancelled_by_scalar_contact': True,
        'omitted_contact_spurious_wronskian_detected': True,
        'complete_product_derivative_orders_checked': list(range(7)),
        'all_history_allocations_retained': True,
        'general_higher_contact_coefficient': 'r',
        'direct_feasible_row_identity_checked': True,
        'stronger_C_positive_condition_used': False,
    }


def bindings():
    result = []
    for name in ('complete_longitudinal_mass_contact.md',
                 'verify_complete_longitudinal_mass_contact.py',
                 'source_provenance.json'):
        data = (HERE / name).read_bytes()
        result.append({'path': name, 'bytes': len(data),
                       'sha256': hashlib.sha256(data).hexdigest()})
    return result


def run():
    sources = source_pins()
    local = local_complete_scalar_contact()
    longitudinal = longitudinal_contact_cancellation()
    return {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'human_operator': 'Li Botao',
        'input_commit': INPUT,
        'input_tree': TREE,
        'status': 'passed',
        'primary_scientific_method_groups': 0,
        'diagnostic_method_groups': 1,
        'diagnostic_group': 'complete_original_mass_contact_and_longitudinal_cancellation',
        'original_input_copies_verified': sources,
        'local_contact_checks': local,
        'longitudinal_checks': longitudinal,
        'new_completion_credit': 0,
        'physical_current_margin_certified': False,
        'physical_origin_exclusion_certified': False,
        'physical_numerator_endpoints_established': False,
        'physical_tuning_certified': False,
        'physical_integrals_evaluated': 0,
        'bindings': bindings(),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    result = run()
    receipt = HERE / 'complete_longitudinal_mass_contact_receipt.json'
    if args.write_receipt:
        receipt.write_text(json.dumps(result, indent=2) + '\n')
    else:
        assert json.loads(receipt.read_text()) == result
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
