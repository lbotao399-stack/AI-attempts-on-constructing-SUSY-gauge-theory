#!/usr/bin/env python3
"""Distinct rational/Casimir review, with no new primary method group.

Reviewer: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Human operator: Li Botao. Reviewed author: /root.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = HERE.parents[5]
INPUT = 'b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b'
TREE = '7938aede45f4573d44e70b93839ba2247a109e24'


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def exact_review_checks():
    # The formula is derived for arbitrary n in the analytic review.
    # These complete-weight evaluations are independent rational checks
    # and include both original N=36 cutoff boundary representations.
    labels = [0, 1, 2, 62, 228, 229, 400]
    for label in labels:
        magnetic_weights = [Fraction(2 * k - label, 2) for k in range(label + 1)]
        full_color_trace = 3 * sum(weight * weight for weight in magnetic_weights)
        assert full_color_trace == Fraction(label * (label + 1) * (label + 2), 4)
        gradient_bound = (label + 1) * full_color_trace
        assert gradient_bound == Fraction(label * (label + 2) * (label + 1)**2, 4)
    # Both root factors in the q/4 bound, and the exact 69/8 ceiling loss.
    for label in range(1, 402):
        assert (label + 1) * (label + 3) < (label + 2)**2
        assert (label + 1)**2 * label * (label + 2) < (label + 2)**4
    for beta in [Fraction(4), Fraction(9, 2), Fraction(16), Fraction(64)]:
        for ceiling_gap in [Fraction(0), Fraction(1, 3), Fraction(1)]:
            j_plus_two = 16 * beta + 1 - ceiling_gap
            upper = (2 + 2 * j_plus_two / beta) / 4
            assert Fraction(69, 8) - upper == (beta - 4 + 4 * ceiling_gap) / (8 * beta)
    assert Fraction(69, 8) / (1 - Fraction(1, 24)) == 9
    assert 36**120 > 24
    assert 3 * (2 * 2 * 9)**2 == 3888
    assert 3 - 2 * 120 == -237
    assert 2 * 3888 == 7776
    assert Fraction(7776 * 2592, 2591) == Fraction(20155392, 2591)
    assert Fraction(20155392, 2591) == 7779 + Fraction(3, 2591)
    # The exact full-label convolution coefficient followed by all colors.
    for label in [62, 228, 229, 400]:
        # The Bessel ratio is symbolic in the proof; the rational value
        # cancels here in the coefficient/Casimir normalization check.
        for ratio in [Fraction(1, 34), Fraction(2, 67), Fraction(1, 3)]:
            coefficient = -ratio / (2 * (label + 1))
            complete_casimir = Fraction(label * (label + 2), 4)
            assert coefficient**2 * complete_casimir == (
                Fraction(label * (label + 2), 16 * (label + 1)**2) * ratio**2)
        assert Fraction(label * (label + 2), (label + 1)**2) > Fraction(3, 4)
    lower = Fraction(3, 4 * 16 * 34**2)
    assert lower == Fraction(3, 73984)
    assert Fraction(81, 36**240) < lower
    return {
        'independent_arithmetic': 'fractions.Fraction; no author algebra imported',
        'complete_magnetic_weight_labels_checked': labels,
        'pointwise_boundary_upper': '9 N^(-120)',
        'complete_source_coefficient_square_upper': '3888 N^(-237)',
        'complete_density_source_square_upper': '7776/(1+m) N^(-237)',
        'physical_plaquette_test_lower': '3/73984',
        'all_three_original_color_derivatives_retained': True,
        'test_is_original_physical_input_not_actual_current': True,
    }


def review():
    boundary = PACKET / 'boundary'
    expected = {
        'boundary/complete_boundary_kernel_envelope.md':
            '70f67c874700d971247a445538d606d56be600de25880e6c892dfc308cc83d16',
        'boundary/verify_complete_boundary_kernel_envelope.py':
            '2d6576e2e4d903889ccf2a356c9c51cdd869e14c9db206c8cf0b23247a9977a8',
        'normalization/exact_full_density_electric_car.md':
            'd7b1acfc994450be525d6b246e990c3c8d76f14a61a70b9058d8beedefccff9d',
    }
    paths = list(expected) + [
        'boundary/complete_boundary_kernel_envelope_receipt.json',
        'boundary/source_provenance.json',
        'reviews/current_margin_boundary_review.md',
        'reviews/verify_current_margin_boundary_review.py',
    ]
    bindings = []
    for path in paths:
        raw = (PACKET / path).read_bytes()
        actual = sha256(raw)
        if path in expected:
            assert actual == expected[path], path
        bindings.append({'path': path, 'sha256': actual, 'bytes': len(raw)})
    source_provenance = json.loads((boundary / 'source_provenance.json').read_text())
    assert source_provenance['input_commit'] == INPUT
    assert source_provenance['input_tree'] == TREE
    for row in source_provenance['sources']:
        raw = (REPOSITORY / row['repository_path']).read_bytes()
        assert len(raw) == row['bytes']
        assert sha256(raw) == row['sha256']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == row['git_blob']
        bindings.append(dict(row))
    assert len(source_provenance['sources']) == 5
    output = subprocess.run(
        [sys.executable, '-I', '-B', str(boundary / 'verify_complete_boundary_kernel_envelope.py')],
        check=True, capture_output=True, text=True)
    replay = json.loads(output.stdout)
    receipt = json.loads((boundary / 'complete_boundary_kernel_envelope_receipt.json').read_text())
    for key in ('command', 'program_sha256', 'proof_sha256', 'python_version', 'sympy_version'):
        receipt.pop(key)
    assert receipt == replay
    assert replay['primary_exact_method_groups'] == 2
    assert replay['new_completion_credit'] == 0
    assert replay['complete_marked_error_relative_bound_certified'] is False
    return {
        'review_inception_commit': INPUT, 'input_commit': INPUT, 'input_tree': TREE,
        'reviewer': '/root/current_margin_audit', 'reviewed_author': '/root',
        'actual_ai_system': 'ChatGPT, GPT-6 Astra Pro', 'human_operator': 'Li Botao',
        'status': 'passed', 'new_completion_credit': 0, 'additional_primary_groups': 0,
        'author_primary_groups_replayed': 2, 'author_receipt_matches_readonly_replay': True,
        'review_checks': exact_review_checks(),
        'analytic_review': {
            'both_boundary_characters_checked': True,
            'all_endpoint_and_leg_signs_checked': True,
            'complete_spatial_sum_before_density_CAR_bound': True,
            'all_original_density_and_source_contacts_retained': True,
            'relative_convolution_shortcut_disproved_on_original_physical_input': True,
            'actual_current_integrated_comparison_still_open': True,
            'full_physical_bound_impossibility_claimed': False,
            'CAR_dependency_separately_reviewed_by_root': True,
        },
        'bindings': bindings,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    result = review()
    data = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.write_receipt:
        (HERE / 'current_margin_boundary_review.json').write_text(data)
    print(data, end='')


if __name__ == '__main__':
    main()
