#!/usr/bin/env python3
"""Read-only gate for complete translation and paired-insertion identities.

The exact identities retain the original interacting normalized numerator.
The remaining signed adjoint Haar center is not evaluated by this program.
The global research index is checked separately on the complete repository.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[4]
INPUT = 'ad7f44f74b498d4f825d7c48bc909ede3d567cd9'
TREE = '406608ae57689d37212ab279fb86d2860363c2db'
PROGRAM = 'translation/verify_complete_translation_character_defect.py'
RECEIPT = 'translation/complete_translation_character_defect_receipt.json'
EXTERNAL = (
    '.github/workflows/b08-bv-translation-20261130.yml',
    'docs/maintenance/research_index.py',
)
PROTECTED = {
    'n1/milestones/ledger.json': '907edb7ca9bf348b5ca547bb87503470527a657d',
    'n1/milestones/B08_refinement_1_5.md': '1628fa0e681cff975e6491bd3547c0bd7790a360',
    'coordination/assessment.json': '378c320d152b09b8a3c6e5e20277fe6c76e2510b',
}
UNPROVED = (
    'one_sided_current_normalized_moment_bound_certified',
    'physical_signed_anchor_certified',
    'remaining_adjoint_haar_signed_center_evaluated',
    'physical_signed_margin_certified',
    'physical_numerator_endpoints_established',
    'physical_determinant_margin_certified',
    'original_admissible_small_ratio_sequence_certified',
    'physical_tuning_certified',
)


def read_json(path):
    return json.loads(path.read_text())


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def packet_paths():
    return {path.relative_to(HERE).as_posix() for path in HERE.rglob('*')
            if path.is_file() and '__pycache__' not in path.parts
            and path.suffix != '.pyc'
            and path.relative_to(HERE).as_posix() != 'verification_manifest.json'}


def check_row(path, row):
    raw = path.read_bytes()
    assert digest(raw) == row['sha256'], str(path)
    assert len(raw) == row['bytes'], str(path)
    assert blob(raw) == row['git_blob'], str(path)
    return raw


def check_common(record):
    assert record['input_commit'] == INPUT and record['input_tree'] == TREE
    assert record['primary_scientific_method_groups'] == 1
    assert record['new_diagnostic_method_groups'] == 0
    assert record['reviewed_score'] == '1011/25'
    assert record['new_completion_credit'] == 0
    for field in ('complete_translation_character_resolution_proved',
                  'complete_paired_insertion_moment_identity_proved',
                  'coherent_insertion_resummation_returns_original_center'):
        assert record[field] is True
    for field in UNPROVED:
        assert record[field] is False


def check_manifest():
    record = read_json(HERE / 'verification_manifest.json')
    check_common(record)
    rows = record['files']
    assert len({row['path'] for row in rows}) == len(rows)
    assert packet_paths() == {row['path'] for row in rows}
    for row in rows:
        check_row(HERE / row['path'], row)
    external = record['external_repository_files']
    assert len(external) == 2
    assert {row['repository_path'] for row in external} == set(EXTERNAL)
    for row in external:
        check_row(REPOSITORY / row['repository_path'], row)
    assert blob((REPOSITORY / EXTERNAL[1]).read_bytes()) == '70243668d5722edf9e7b4619456a37fcbf0571f8'
    assert record['generated_index_checked_separately'] is True
    assert record['historical_variational_replay_commit'] == 'af8a1738822ea8644907c49dd702af12c2b6bfbd'
    for field in ('all_inherited_scientific_sources_and_workflows_unchanged',
                  'actual_gamma_zero_weighted_history_mismatch_retained',
                  'direct_ward_and_ledger_unchanged'):
        assert record[field] is True
    return record


def check_sources():
    record = read_json(HERE / 'input_provenance.json')
    assert record['input_commit'] == INPUT and record['input_tree'] == TREE
    assert record['complete_input_tree_leaves'] == 4615
    assert record['source_copies'] == []
    inherited = record['inherited_repository_inputs']
    lookup = {row['repository_path']: row for row in inherited}
    assert len(lookup) == len(inherited) == record['original_source_paths'] == 21
    for name, row in lookup.items():
        check_row(REPOSITORY / name, row)
    blobs = {row['git_blob'] for row in inherited}
    assert len(blobs) == record['unique_original_source_blobs'] == 18
    declarations = record['component_source_declarations']
    assert len(declarations) == 33
    assert {row['component'] for row in declarations} == {'translation', 'moment', 'signed'}
    assert {row['repository_path'] for row in declarations} == set(lookup)
    for row in declarations:
        assert {key: value for key, value in row.items() if key != 'component'} == lookup[row['repository_path']]
    assert {row['path']: row['git_blob'] for row in record['protected_original_files']} == PROTECTED
    for row in record['protected_original_files']:
        check_row(REPOSITORY / row['path'], row)
    assert record['direct_ward'] == {
        'pr': 227, 'head': '9696f48a5e17299b1bb838ff9c895072f864f1db',
        'branch': 'work/149-adjoint-force-20261129', 'changed': False,
    }
    assert record['original_physical_source_replaced'] is False
    assert record['actual_c2_normalization_replaced'] is False
    return {'whole_inherited_source_paths': len(lookup), 'distinct_source_blobs': len(blobs),
            'component_source_declarations': len(declarations), 'source_copies': 0,
            'protected_original_files': 3}


def check_receipt():
    record = read_json(HERE / RECEIPT)
    assert record['input_commit'] == INPUT and record['input_tree'] == TREE
    assert record['passed'] is True
    assert record['new_primary_method_groups'] == 1
    assert record['new_diagnostic_method_groups'] == record['new_completion_credit'] == 0
    assert record['reviewed'] == '1011/25' and record['target'] == '809/20'
    for field in ('same_mass_endpoint_signs_established', 'determinant_margin_established',
                  'admissible_small_ratio_sequence_established',
                  'uniform_physical_signal_bound_established',
                  'direct_ward_changed', 'ledger_changed'):
        assert record[field] is False
    source = read_json(HERE / 'translation/source_provenance.json')
    assert record['sources'] == source['sources'] and len(record['sources']) == 7
    for row in record['sources']:
        check_row(REPOSITORY / row['repository_path'], row)
    expected = {HERE / path for path in (
        'translation/complete_translation_character_defect.md', PROGRAM,
        'translation/source_provenance.json',
        'moment/complete_paired_insertion_haar_moments.md', 'moment/source_provenance.json',
    )}
    assert {REPOSITORY / row['repository_path'] for row in record['artifacts']} == expected
    assert len(record['artifacts']) == 5
    for row in record['artifacts']:
        check_row(REPOSITORY / row['repository_path'], row)
    characters = record['complete_character_checks']
    assert [row['period'] for row in characters] == [36, 39]
    for row in characters:
        period = row['period']
        assert row['one_dimensional_characters_retained'] == period
        assert row['all_sink_probe_pairs_checked'] == period**2
        assert row['independent_history_charge_pairs_checked'] == period**2
        assert row['all_character_sums_exact'] is True
        assert row['alternating_inverse_fourier_exact_at_all_sites'] is True
        assert row['physical_source_values_computed'] is False
        assert row['original_point_probe_fourier_factor'] == '1/N^3'
        assert row['two_history_point_probe_fourier_factor'] == '1/N^6'
    assert characters[0]['alternating_character_support'] == [18]
    assert characters[1]['alternating_character_support'] == list(range(39))
    assert characters[1]['odd_period_weighted_source_factor'] == '8/N^6'
    reflection = record['full_reflected_insertions']
    assert reflection['full_wilson_insertion_reflection'] == 'lambda^T C W lambda - 16 Sigma'
    assert reflection['scalar_insertion_reflection'] == '-Sigma'
    assert reflection['full_even_insertion_reflection_squared'] == 'identity'
    assert reflection['full_scalar_and_wilson_contacts_retained'] is True
    assert reflection['physical_pfaffian_coefficients_evaluated'] is False
    algebra = record['complete_signed_source_algebra']
    assert algebra['complete_degree_exchange_identity'] is True
    assert algebra['pointwise_unequal_degree_pure_electric_zero_claimed'] is False
    assert algebra['physical_signed_value_or_moment_dominance_computed'] is False
    assert algebra['complex_source_coefficients_retained'] == 8
    assert algebra['complete_signed_products_retained'] == 4
    assert algebra['complete_squared_moduli_retained'] == 8
    assert algebra['all_nonconstant_product_multipliers'] == [-2] * 4
    assert algebra['full_domain_coefficient'] == '-1/4'
    assert algebra['ordered_domain_coefficient'] == '-1/2'
    assert algebra['reversed_square_difference_coefficient'] == '1/8'
    assert algebra['resummed_center_coefficient'] == '1/2'
    assert algebra['resummed_center_is_original_unknown'] is True
    assert record['first_admitted_cutoff'] == {
        'N': 36, 'full_insertion_upper_degree_each_history': 10077695,
        'nonconstant_ordered_insertion_degree_pairs': 101559956668415,
        'original_majorana_generators': 20155392,
        'physical_coefficients_materialized': False,
    }
    return record


def bindings(record):
    rows = record['bindings']
    if isinstance(rows, dict):
        return rows.items()
    return [(row['path'], row) for row in rows]


def check_reviews():
    count = 0
    for name, author, component in (
        ('reviews/moment_translation_review.json', '/root/translation_defect', 'moment'),
        ('reviews/translation_moment_review.json', '/root/one_sided_haar', 'translation'),
        ('reviews/translation_scope_review.json', '/root/translation_scope', 'translation_scope'),
    ):
        record = read_json(HERE / name)
        assert record['input_commit'] == INPUT and record['input_tree'] == TREE
        assert author in record['reviewer'] and record['reviewed_component'] == component
        assert record['passed'] is True and record['contributions_disclosed'] is True
        for field in ('new_primary_method_groups', 'new_diagnostic_method_groups', 'new_completion_credit'):
            assert record[field] == 0
        rows = dict(bindings(record))
        assert name.removesuffix('.json') + '.md' in rows
        for path, row in rows.items():
            check_row(HERE / path, row)
            count += 1
        assert record['separately_attributed_analytic_review'] is True
        if component in ('translation', 'moment'):
            required = {path for path in packet_paths() if path.startswith(component + '/')}
            assert required <= set(rows)
        else:
            required = {path for path in packet_paths()
                        if path.split('/')[0] in ('translation', 'moment', 'signed')}
            assert required <= set(rows)
    maintenance = (HERE / 'reviews/translation_maintenance_review.md').read_text()
    assert '/root/translation_scope' in maintenance
    for path in EXTERNAL:
        assert digest((REPOSITORY / path).read_bytes()) in maintenance
        count += 1
    assert digest((HERE / 'verify_packet.py').read_bytes()) in maintenance
    return count + 1


def check_acceptance():
    record = read_json(HERE / 'acceptance/acceptance_decision.json')
    check_common(record)
    assert record['target_score'] == '809/20' and record['target_established'] is False
    assert '/root/translation_scope' in record['scope_reviewer']
    assert record['scope_reviewer_contributions_disclosed'] is True
    assert record['separately_attributed_analytic_reviews'] is True
    assert record['reviews_claim_noncontributor_independence'] is False
    assert record['ledger_or_direct_ward_changed'] is False
    actual = set()
    for row in record['bindings']:
        if 'repository_path' in row:
            check_row(REPOSITORY / row['repository_path'], row)
            actual.add(('repository', row['repository_path']))
        else:
            check_row(HERE / row['path'], row)
            actual.add(('packet', row['path']))
    expected = {('packet', path) for path in packet_paths() if path != 'acceptance/acceptance_decision.json'}
    expected.update(('repository', path) for path in EXTERNAL)
    assert actual == expected and len(actual) == len(record['bindings'])
    canonical = read_json(HERE / 'acceptance/canonical_input_audit.json')
    assert canonical['input_commit'] == INPUT and canonical['input_tree'] == TREE
    assert canonical['atomic_leaves'] == 86 and canonical['exact_atomic_weight_sum'] == '100'
    assert canonical['route_totals'] == {'native_original': '25', 'native_corners': '26', 'wilson_majorana': '1011/25'}
    assert canonical['aggregate_provenance_sha256'] == digest((HERE / 'input_provenance.json').read_bytes())
    for field in ('criteria_changed', 'ledger_changed', 'assessment_changed', 'direct_ward_changed',
                  'bv_qme_and_direct_ward_histories_merged', 'target_established'):
        assert canonical[field] is False
    return len(record['bindings'])


def replay():
    completed = subprocess.run(
        [sys.executable, '-I', '-B', str(HERE / PROGRAM)], cwd=REPOSITORY,
        capture_output=True, text=True, check=True, timeout=600,
    )
    assert json.loads(completed.stdout) == {
        'passed': True, 'disposition': 'matched frozen receipt; no files written',
        'new_primary_method_groups': 1, 'new_diagnostic_method_groups': 0,
        'new_completion_credit': 0, 'physical_sign_certificate': False,
    }
    return [{'program': PROGRAM, 'receipt': RECEIPT, 'primary_groups': 1,
             'exit_code': completed.returncode,
             'stdout_sha256': digest(completed.stdout.encode())}]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    options = parser.parse_args()
    assert importlib.metadata.version('sympy') == '1.14.0'
    assert importlib.metadata.version('mpmath') == '1.3.0'
    manifest = check_manifest()
    sources = check_sources()
    receipt = check_receipt()
    reviews = check_reviews()
    acceptance = check_acceptance()
    replays = replay() if options.replay else []
    assert check_manifest() == manifest and check_sources() == sources
    assert check_receipt() == receipt
    assert check_reviews() == reviews and check_acceptance() == acceptance
    print(json.dumps({
        'passed': True, 'input_commit': INPUT, 'input_tree': TREE,
        'frozen_packet_files': len(manifest['files']), **sources,
        'review_bindings': reviews, 'acceptance_bindings': acceptance,
        'primary_scientific_method_groups': 1, 'new_diagnostic_method_groups': 0,
        'separately_attributed_analytic_reviews': 3,
        'reviews_claim_noncontributor_independence': False,
        'scope_review_contributions_disclosed': True,
        'replays': replays, 'all_replays_read_only': True,
        'complete_translation_character_resolution_proved': True,
        'complete_paired_insertion_moment_identity_proved': True,
        'coherent_insertion_resummation_returns_original_center': True,
        'transport_used_to_infer_an_uncontrolled_anchor': False,
        'all_parity_channels_momenta_contacts_and_both_histories_retained': True,
        'actual_gamma_zero_weighted_history_mismatch_retained': True,
        **{field: False for field in UNPROVED},
        'reviewed_score': '1011/25=40.44', 'new_completion_credit': 0,
        'direct_ward_and_ledger_unchanged': True, 'existing_workstream_pull_request': 239,
        'all_inherited_scientific_sources_and_workflows_unchanged': True,
        'generated_research_index_checked_separately': True,
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
