#!/usr/bin/env python3
"""Exact complete-source signed Ward algebra; one primary method group.

No physical compact integral or original source coefficient is evaluated.
Default execution is read-only and checks the complete frozen receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
INPUT = '241518db6c7078a89101b7c955c6997ca5dba7c6'
TREE = '05b46f992853aaa063f029d7cc6b3f994bc1ae9e'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def zero(expression):
    assert sp.cancel(sp.expand(expression)) == 0, expression


def source_pins():
    registry = json.loads((HERE / 'source_provenance.json').read_text())
    assert registry['input_commit'] == INPUT and registry['input_tree'] == TREE
    assert len(registry['sources']) == 5
    for row in registry['sources']:
        raw = (HERE / row['copy']).read_bytes()
        assert row['input_commit'] == INPUT
        assert len(raw) == row['bytes']
        assert hashlib.sha256(raw).hexdigest() == row['sha256']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == row['git_blob']
    return len(registry['sources'])


def paired_thermal_algebra():
    # x=exp(E), y=exp((N/2-t)E). They are algebraically independent
    # for verifying the centered identity at every allowed separation.
    # scale is the complete product-of-eigenvalues factor, not a source.
    x, y, scale, norm, gamma, mixed, gamma_mixed = sp.symbols(
        'x y scale norm gamma mixed gamma_mixed', nonzero=True)
    positive_difference = (x - 1/x) / 2
    sine_image = (y - 1/y) / 2
    cosine_image = (y + 1/y) / 2
    forward_image = scale*y
    reverse_image = scale/y

    ordinary_at_t = (forward_image + reverse_image)*norm
    gamma_at_t = -(forward_image - reverse_image)*gamma
    zero(ordinary_at_t - 2*scale*cosine_image*norm)
    zero(gamma_at_t + 2*scale*sine_image*gamma)

    ordinary_plus = (forward_image/x + reverse_image*x)*norm
    ordinary_minus = (forward_image*x + reverse_image/x)*norm
    gamma_plus = -(forward_image/x - reverse_image*x)*gamma
    gamma_minus = -(forward_image*x - reverse_image/x)*gamma
    zero((ordinary_plus - ordinary_minus)/2
         + 2*scale*positive_difference*sine_image*norm)
    zero((gamma_plus - gamma_minus)/2
         - 2*scale*positive_difference*cosine_image*gamma)

    electric_ordinary_plus = (forward_image/x + reverse_image*x)*mixed
    electric_ordinary_minus = (forward_image*x + reverse_image/x)*mixed
    electric_gamma_plus = -(forward_image/x - reverse_image*x)*gamma_mixed
    electric_gamma_minus = -(forward_image*x - reverse_image/x)*gamma_mixed
    zero((electric_ordinary_plus - electric_ordinary_minus)/2
         + 2*scale*positive_difference*sine_image*mixed)
    zero((electric_gamma_plus - electric_gamma_minus)/2
         - 2*scale*positive_difference*cosine_image*gamma_mixed)
    zero(((ordinary_plus - ordinary_minus)/2).subs(x, 1))
    zero(((gamma_plus - gamma_minus)/2).subs(x, 1))

    # Both even and odd allowed periods: no integer-half-period assumption.
    for N in (36, 39):
        t = N//3
        u = sp.symbols('u', nonzero=True)
        substitution = {x: u**2, y: u**(N - 2*t)}
        zero((forward_image + reverse_image
              - 2*scale*cosine_image).subs(substitution))
        zero(((ordinary_plus - ordinary_minus)/2
              + 2*scale*positive_difference*sine_image*norm).subs(substitution))

    # Full four-output convention: multiplication by gamma_0 preserves
    # the spinor norm while reversing this coherent-adjoint matrix.
    gamma0 = sp.diag(1, 1, -1, -1)
    reflection = sp.Matrix([[0, 0, 0, 1], [0, 0, -1, 0],
                            [0, -1, 0, 0], [1, 0, 0, 0]])
    assert gamma0.conjugate().T*gamma0 == sp.eye(4)
    assert reflection.T == reflection and reflection**2 == sp.eye(4)
    assert gamma0*reflection*gamma0 == -reflection
    return {
        'generic_paired_thermal_laurent_identities': 'passed',
        'centered_derivative_factor': 'sinh(E)',
        'equal_eigenvalue_derivative': '0',
        'finite_even_and_odd_period_checks': [36, 39],
        'complete_spinor_outputs_in_adjoint_check': 4,
        'S0_adjoint_transformation_checked': True,
    }


def same_mass_algebra():
    c1, c2, dc1, dc2, b1, b2, m = sp.symbols('c1 c2 dc1 dc2 b1 b2 m')
    s1, s2 = -b1-m*c1, -b2-m*c2
    tau1, tau2 = (dc2-s1)/2, (dc1-s2)/2
    numerator = s2*tau1-s1*tau2
    determinant = c1*tau2-c2*tau1
    wronskian = c1*dc1-c2*dc2
    longitudinal = dc1*b1-dc2*b2
    transverse = c1*b2-c2*b1
    zero(numerator - (dc1*tau1-dc2*tau2))
    zero(2*numerator - (-dc1*s1+dc2*s2))
    zero(2*numerator - (m*wronskian+longitudinal))
    zero(2*determinant - (wronskian+transverse))
    zero(wronskian*tau1 - c1*numerator-dc2*determinant)
    zero(wronskian*tau2 - c2*numerator-dc1*determinant)
    zero(2*numerator.subs(m, -longitudinal/wronskian))
    zero(numerator/determinant
         - (m*wronskian+longitudinal)/(wronskian+transverse))

    # A polynomial check with four formally independent complete sectors.
    # All sixteen ordered pairs occur. This is distributivity, not a
    # four-sector physical model or an assignment of Wilson source data.
    sector_count = 4
    rows = [sp.symbols(f'{name}0:{sector_count}')
            for name in ('c1_', 'c2_', 'dc1_', 'dc2_', 's1_', 's2_', 'tau1_', 'tau2_')]
    c1s, c2s, dc1s, dc2s, s1s, s2s, tau1s, tau2s = rows
    full_delta = sum(c1s)*sum(tau2s)-sum(c2s)*sum(tau1s)
    paired_delta = sum(c1s[p1]*tau2s[p2]-c2s[p1]*tau1s[p2]
                       for p1 in range(sector_count) for p2 in range(sector_count))
    full_P = sum(dc1s)*sum(tau1s)-sum(dc2s)*sum(tau2s)
    paired_P = sum(dc1s[p1]*tau1s[p2]-dc2s[p1]*tau2s[p2]
                  for p1 in range(sector_count) for p2 in range(sector_count))
    zero(full_delta-paired_delta)
    zero(full_P-paired_P)
    # One off-diagonal coefficient certifies that the full algebra has
    # not silently changed to same-sector products only.
    assert sp.expand(paired_delta).coeff(c1s[0]*tau2s[1]) == 1
    assert sp.expand(paired_P).coeff(dc2s[0]*tau2s[1]) == -1

    # Complete mass differentiation keeps the normalization response.
    mass = sp.symbols('mass', real=True)
    partition = sp.Function('partition')(mass)
    full_wronskian = sp.Function('full_wronskian')(mass)
    full_longitudinal = sp.Function('full_longitudinal')(mass)
    full_expression = mass*full_wronskian+full_longitudinal
    full_numerator = partition**2*full_expression/2
    zero(2*sp.diff(full_numerator, mass)/partition**2
         - sp.diff(full_expression, mass)
         - 2*sp.diff(partition, mass)*full_expression/partition)
    return {
        'longitudinal_original_Ward_numerator_identity': 'passed',
        'transverse_original_Ward_determinant_identity': 'passed',
        'same_mass_feasibility_and_regular_ratio_identities': 'passed',
        'independent_formal_momentum_sectors_in_distributive_check': sector_count,
        'ordered_independent_sector_pairs_checked': sector_count**2,
        'off_diagonal_sector_products_present': True,
        'complete_mass_normalization_response_identity': 'passed',
        'physical_sector_coefficients_assigned': 0,
    }


def complete_source_gram_algebra():
    electric, magnetic, mixed = sp.symbols('electric magnetic mixed', real=True)
    full_current = electric+magnetic+2*mixed
    full_difference = electric+magnetic-2*mixed
    crossed = electric-magnetic
    electric_response = -electric-mixed
    gram = sp.Matrix([[electric, mixed], [mixed, magnetic]])
    entire_source_change = sp.Matrix([[1, 1], [1, -1]])
    assert entire_source_change*gram*entire_source_change.T == sp.Matrix(
        [[full_current, crossed], [crossed, full_difference]])
    zero(full_current*full_difference-crossed**2-4*gram.det())
    zero(electric_response/(-full_current)-sp.Rational(1, 2)
         - crossed/(2*full_current))
    zero(full_current-full_difference-4*mixed)
    # Exact normalized squared form of the Cauchy margin. Its sign is
    # inherited from the full physical Gram, not assigned here.
    zero(full_difference/full_current
         - (crossed/full_current)**2
         - 4*gram.det()/full_current**2)
    return {
        'complete_E_plus_B_and_E_minus_B_Gram_change': 'passed',
        'all_four_mixed_source_terms_retained': True,
        'Gram_determinant_multiplier': 4,
        'feasible_set_signed_ratio_identity': 'passed',
        'strict_comparison_equivalent_to_mixed_derivative_sign': 'passed',
        'actual_mixed_derivative_sign_certified': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Write the author receipt; default verifies only.')
    args = parser.parse_args()
    source_count = source_pins()
    receipt = {
        'status': 'passed',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'human_operator': 'Li Botao',
        'date': '29 November 2026, America/New_York',
        'input_commit': INPUT, 'input_tree': TREE,
        'primary_scientific_method_groups': 1,
        'primary_group': 'Complete paired thermal and same-mass signed Ward polynomial identities',
        'source_inputs_checked': source_count,
        'proof_sha256': digest(HERE/'complete_momentum_signed_ward_relation.md'),
        'verifier_sha256': digest(Path(__file__)),
        'provenance_sha256': digest(HERE/'source_provenance.json'),
        'paired_thermal_checks': paired_thermal_algebra(),
        'same_mass_and_independent_history_checks': same_mass_algebra(),
        'complete_source_Gram_checks': complete_source_gram_algebra(),
        'physical_original_haar_centers_evaluated': 0,
        'physical_current_margin_certified': False,
        'physical_integrated_origin_exclusion_certified': False,
        'physical_numerator_endpoints_established': False,
        'physical_determinant_margin_certified': False,
        'original_admissible_small_ratio_family_certified': False,
        'physical_tuning_certified': False,
        'new_completion_credit': 0,
        'reviewed_score': '1011/25',
        'symbolic_runtime': 'SymPy '+sp.__version__,
        'scope': 'Exact algebra and conditional source comparison only; no physical sign or relative-norm bound assigned.',
    }
    serialized = json.dumps(receipt, indent=2, sort_keys=True)+'\n'
    destination = HERE/'complete_momentum_signed_ward_relation_receipt.json'
    if args.write:
        destination.write_text(serialized)
    else:
        assert destination.read_text() == serialized, 'Frozen author receipt differs from exact replay.'
    print(serialized, end='')


if __name__ == '__main__':
    main()
