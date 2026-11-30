#!/usr/bin/env python3
"""Read-only gate for the complete anchor enclosure; no physical sign claim.

The analytic enclosure is for the original interacting normalized numerator.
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
INPUT = 'a3332e6d445366384854f5ca3e9ce80ce0f28ff1'
TREE = '1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2'
PROGRAM = 'haar/verify_complete_conditional_haar_anchor_enclosure.py'
RECEIPT = 'haar/complete_conditional_haar_anchor_enclosure_receipt.json'
EXTERNAL = (
    '.github/workflows/b08-bv-anchor-20261130.yml',
    'docs/maintenance/research_index.py',
)
PROTECTED = {
    'n1/milestones/ledger.json': '907edb7ca9bf348b5ca547bb87503470527a657d',
    'n1/milestones/B08_refinement_1_5.md': '1628fa0e681cff975e6491bd3547c0bd7790a360',
    'coordination/assessment.json': '378c320d152b09b8a3c6e5e20277fe6c76e2510b',
}
UNPROVED = (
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
    assert record['complete_current_normalized_enclosure_proved'] is True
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
    assert record['complete_input_tree_leaves'] == 4591
    assert record['source_copies'] == []
    inherited = record['inherited_repository_inputs']
    lookup = {row['repository_path']: row for row in inherited}
    assert len(lookup) == len(inherited) == record['original_source_paths'] == 22
    for name, row in lookup.items():
        check_row(REPOSITORY / name, row)
    blobs = {row['git_blob'] for row in inherited}
    assert len(blobs) == record['unique_original_source_blobs'] == 19
    declarations = record['component_source_declarations']
    assert len(declarations) == 29
    assert {row['component'] for row in declarations} == {'reflection', 'haar', 'signed'}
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
    assert record['primary_method_groups'] == 1
    assert record['diagnostic_method_groups'] == record['new_completion_credit'] == 0
    assert record['reviewed_score'] == '1011/25' and record['target_score'] == '809/20'
    assert record['actual_complete_law_enclosure_certified'] is True
    for field in ('physical_integral_numerically_evaluated', 'physical_anchor_established',
                  'physical_sign_excluded', 'same_mass_endpoint_bracket',
                  'determinant_margin', 'admissible_small_ratio_sequence',
                  'mass_transport_used_for_sign', 'original_character_cutoff_changed',
                  'direct_Ward_changed', 'ledger_changed',
                  'inherited_scientific_verifiers_replayed'):
        assert record[field] is False
    for field in ('full_original_Pfaffian_preserved', 'actual_c2_normalization_preserved',
                  'both_independent_histories_and_arcs_preserved',
                  'gamma_zero_weighted_history_gap_square_mismatch_preserved',
                  'full_Wilson_source_and_scalar_contacts_preserved'):
        assert record[field] is True
    assert record['numerical_physical_fixtures'] == 0
    expected_bindings = {'complete_conditional_haar_anchor_enclosure.md',
                         'source_provenance.json',
                         'verify_complete_conditional_haar_anchor_enclosure.py'}
    assert {row['path'] for row in record['bindings']} == expected_bindings
    assert len(record['bindings']) == 3
    for row in record['bindings']:
        check_row(HERE / 'haar' / row['path'], row)
    assert sum(record['checks'].values()) == 1127
    exact = record['N36_exact']
    for key, expected in {
        'period': 36, 'time': 12, 'mass': '0', 'beta': '4*log(36)',
        'Grassmann_generators': 20155392, 'Pfaffian_degree': 10077696,
        'paired_cofactor_exponent': 20155390, 'Wilson_center_power': 8957952,
        'actual_current_lower_exp_exponent': 3377894400,
        'actual_current_lower_beta_exponent': 98537472,
        'actual_current_inverse_squared_exp_exponent': 6755788800,
        'actual_current_inverse_squared_beta_exponent': 197074944,
        'actual_current_inverse_squared_volume': 2176782336,
        'complete_probe_Frobenius_squared_upper': 96,
        'complete_centered_row_Frobenius_squared_upper': 1119744,
        'normalized_numerator_coefficient': 233994140164030464,
        'complete_law_interval_radius': '2304*36**9*8**20155390*exp(6755788800)*(4*log(36))**197074944*(1-36**(-8957952))',
        'actual_current_lower_bound': 'exp(-3377894400)/(46656*(4*log(36))**98537472)',
    }.items():
        assert exact[key] == expected
    assert exact['mass_window'] == ['-1/2592', '1/2592']
    assert exact['interval_contains_zero'] is True
    assert exact['interacting_P_value_evaluated'] is False
    assert exact['remaining_signed_adjoint_Haar_mean_evaluated'] is False
    return record


def bindings(record):
    rows = record['bindings']
    if isinstance(rows, dict):
        return rows.items()
    return [(row['path'], row) for row in rows]


def check_reviews():
    count = 0
    for name, author, component in (
        ('reviews/haar_reflection_review.json', '/root/anchor_reflection', 'haar'),
        ('reviews/reflection_haar_review.json', '/root/anchor_haar', 'reflection'),
        ('reviews/anchor_scope_review.json', '/root/anchor_acceptance', 'anchor_scope'),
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
        if component in ('haar', 'reflection'):
            assert record['author_independent_analytic_review'] is True
            required = {path for path in packet_paths() if path.startswith(component + '/')}
            assert required <= set(rows)
        else:
            required = {path for path in packet_paths()
                        if path.split('/')[0] in ('haar', 'reflection', 'signed')}
            assert required <= set(rows)
    maintenance = (HERE / 'reviews/anchor_maintenance_review.md').read_text()
    assert '/root/anchor_acceptance' in maintenance
    for path in EXTERNAL:
        assert digest((REPOSITORY / path).read_bytes()) in maintenance
        count += 1
    assert digest((HERE / 'verify_packet.py').read_bytes()) in maintenance
    return count + 1


def check_acceptance():
    record = read_json(HERE / 'acceptance/acceptance_decision.json')
    check_common(record)
    assert record['target_score'] == '809/20' and record['target_established'] is False
    assert '/root/anchor_acceptance' in record['scope_reviewer']
    assert record['scope_reviewer_contributions_disclosed'] is True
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
        'passed': True, 'receipt_matches': True, 'write_receipt': False,
        'primary_method_groups': 1, 'diagnostic_method_groups': 0,
        'actual_complete_law_enclosure_certified': True,
        'physical_anchor_established': False, 'physical_sign_excluded': False,
        'physical_integral_numerically_evaluated': False,
        'new_completion_credit': 0, 'checks': 1127,
        'receipt_sha256': digest((HERE / RECEIPT).read_bytes()),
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
        'distinct_primary_analytic_reviews': 1, 'distinct_reflection_audit_review': True,
        'scope_review_contributions_disclosed': True,
        'replays': replays, 'all_replays_read_only': True,
        'complete_current_normalized_enclosure_proved': True,
        'symmetric_enclosure_contains_zero': True,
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
