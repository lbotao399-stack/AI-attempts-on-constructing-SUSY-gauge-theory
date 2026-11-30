#!/usr/bin/env python3
"""Read-only gate for two joined exact methods, with no physical tuning claim.

The original current-normalized conditional Gram inequality is an analytic
bound in physical trace quantities. Those quantities are not numerically
signed here. The mutable global research index is checked on the full tree.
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
INPUT = '68306a29bb3d471f80a9a26ea6eef71748582087'
TREE = '861cfa68c2399b576c5045c969661a8b6559d950'
EXTERNAL = (
    '.github/workflows/b08-bv-conditional-20261130.yml',
    'docs/maintenance/research_index.py',
)
PRIMARY = (
    ('conditional/verify_complete_conditional_current_covariance.py',
     'conditional/complete_conditional_current_covariance_receipt.json'),
    ('mass/verify_complete_two_mass_center_resolvent.py',
     'mass/complete_two_mass_center_resolvent_receipt.json'),
)
PROTECTED = {
    'n1/milestones/ledger.json': '907edb7ca9bf348b5ca547bb87503470527a657d',
    'n1/milestones/B08_refinement_1_5.md': '1628fa0e681cff975e6491bd3547c0bd7790a360',
    'coordination/assessment.json': '378c320d152b09b8a3c6e5e20277fe6c76e2510b',
}
UNPROVED = (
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
    if isinstance(row, str):
        assert digest(raw) == row, str(path)
    else:
        assert digest(raw) == row['sha256'], str(path)
        if 'bytes' in row:
            assert len(raw) == row['bytes'], str(path)
        if 'git_blob' in row:
            assert blob(raw) == row['git_blob'], str(path)
    return raw


def check_common(record):
    assert record['input_commit'] == INPUT and record['input_tree'] == TREE
    assert record['primary_scientific_method_groups'] == 2
    assert record['new_diagnostic_method_groups'] == 0
    assert record['reviewed_score'] == '1011/25'
    assert record['new_completion_credit'] == 0
    assert record['conditional_current_normalized_gram_bound_proved'] is True
    assert record['complete_two_mass_source_polynomial_identity_proved'] is True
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
    assert record['all_inherited_scientific_sources_and_workflows_unchanged'] is True
    assert record['actual_gamma_zero_weighted_history_mismatch_retained'] is True
    assert record['direct_ward_and_ledger_unchanged'] is True
    return record


def check_sources():
    record = read_json(HERE / 'input_provenance.json')
    assert record['input_commit'] == INPUT and record['input_tree'] == TREE
    assert record['complete_input_tree_leaves'] == 4565
    copies = record['source_copies']
    inherited = record['inherited_repository_inputs']
    assert not copies and len(inherited) == 20
    paths, blobs = set(), set()
    for row in inherited:
        check_row(REPOSITORY / row['repository_path'], row)
        paths.add(row['repository_path'])
        blobs.add(row['git_blob'])
    assert len(paths) == record['original_source_paths'] == 20
    assert len(blobs) == record['unique_original_source_blobs'] == 16
    assert len(record['component_source_declarations']) == 27
    lookup = {row['repository_path']: row for row in inherited}
    for row in record['component_source_declarations']:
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
    return {'whole_inherited_source_paths': 20, 'distinct_source_blobs': 16,
            'component_source_declarations': 27, 'source_copies': 0,
            'protected_original_files': 3}


def check_receipts():
    conditional = read_json(HERE / PRIMARY[0][1])
    assert conditional['input_commit'] == INPUT and conditional['input_tree'] == TREE
    assert conditional['primary_scientific_method_groups'] == 1
    assert conditional['diagnostic_method_groups'] == 0
    assert conditional['new_completion_credit'] == 0
    for name, row in conditional['artifacts'].items():
        check_row(HERE / 'conditional' / name, row)
    assert len(conditional['inherited_sources']) == 7
    for row in conditional['inherited_sources']:
        check_row(REPOSITORY / row['repository_path'], row)
    for field in ('physical_endpoint_bracket', 'physical_determinant_margin',
                  'original_small_ratio_sequence', 'direct_Ward_lane_modified', 'ledger_modified'):
        assert conditional[field] is False
    joined = conditional['joined_method']
    assert joined['complete_conditional_Gram']['physical_smallness_evaluated'] is False
    assert joined['same_mass_determinant']['electric_mean_signed'] is False
    assert joined['weighted_history_mismatch']['unweighted_numerator_zero_cancellation'] is False
    assert joined['weighted_history_mismatch']['physical_eigenvalues_assigned'] is False

    mass = read_json(HERE / PRIMARY[1][1])
    provenance = mass['source_provenance']
    assert provenance['input_commit'] == INPUT and provenance['input_tree'] == TREE
    assert provenance['source_count'] == len(provenance['sources']) == 8
    check_row(HERE / 'mass/source_provenance.json', provenance['manifest_sha256'])
    for row in provenance['sources']:
        check_row(REPOSITORY / row['repository_path'], row)
    check_row(HERE / 'mass/complete_two_mass_center_resolvent.md', mass['proof_sha256'])
    check_row(HERE / PRIMARY[1][0], mass['verifier_sha256'])
    assert mass['joined_exact_method_groups'] == 1
    polynomial = mass['complete_polynomial_mass_comparison']
    assert polynomial['all_even_monomials'] == 128
    assert polynomial['all_cofactor_matrix_entries_verified'] == 64
    assert polynomial['mass_shift_and_difference_identities'] == 256
    assert polynomial['full_scalar_insertion_derivative_identities'] == 640
    assert polynomial['kernel_rank'] == 6 and polynomial['vacuum_pfaffian_at_kernel'] == '0'
    assert polynomial['fixture_is_not_a_physical_lattice_replacement'] is True
    assert polynomial['density_difference_is_required'] is True
    assert polynomial['propagated_resolvent_difference_is_required'] is True
    assert polynomial['physical_signed_mass_comparison_established'] is False
    center = mass['complete_center_and_normalization']
    assert center['complete_source_products'] == 4 and center['retained_endpoint_mass_response_terms'] == 8
    assert center['polarized_mass_difference_factor'] == '1/4'
    assert center['omitting_any_response_term_fails'] == list(range(1, 9))
    assert center['actual_current_denominator_difference_retained'] is True
    assert center['one_absolute_endpoint_anchor_still_required'] is True
    assert center['same_mass_normalization_contact_sign_verified'] is True
    assert mass['finite_scalar_Ward_contact']['bare_Wronskian_slope_cancels'] is True
    assert mass['finite_scalar_Ward_contact']['fixed_gauge_Ward_identity_assumed'] is False
    scope = mass['physical_scope']
    for field in ('actual_signed_endpoint_anchor', 'actual_signed_mass_comparison',
                  'actual_current_relative_covariance_bound', 'determinant_margin_on_numerator_zero_set',
                  'original_admissible_small_ratio_sequence', 'direct_Ward_modified', 'ledger_modified'):
        assert scope[field] is False
    for field in ('both_electric_boundaries', 'both_thermal_arcs', 'both_independent_histories',
                  'all_momenta_and_both_spatial_parities', 'full_oriented_Pfaffian_and_source_contacts',
                  'history_gap_square_mismatch_with_gamma_zero_weight'):
        assert scope[field] is True
    assert scope['actual_current_denominator'] == '(Z_N c_2)^2'
    assert scope['beta_N'] == '4 log N' and scope['score'] == '1011/25=40.44'
    return 2


def check_reviews():
    count = 0
    for name, author, component in (
        ('reviews/mass_conditional_review.json', '/root/mass_difference', 'conditional'),
        ('reviews/gap_mass_review.json', '/root/conditional_gap', 'mass'),
    ):
        record = read_json(HERE / name)
        assert record['input_commit'] == INPUT and record['input_tree'] == TREE
        assert author in record['reviewer'] and record['reviewed_component'] == component
        assert record['author_independent_analytic_review'] is True
        assert record['passed'] is True
        for field in ('new_primary_method_groups', 'new_diagnostic_method_groups', 'new_completion_credit'):
            assert record[field] == 0
        bindings = record['bindings']
        for path, row in bindings.items():
            check_row(HERE / path, row)
            count += 1
        component_paths = {path for path in packet_paths() if path.startswith(component + '/')}
        assert component_paths <= set(bindings)
    scope = read_json(HERE / 'reviews/conditional_scope_review.json')
    assert scope['input_commit'] == INPUT and scope['input_tree'] == TREE
    assert '/root/conditional_scope' in scope['reviewer']
    assert scope['passed'] is True and scope['contributions_disclosed'] is True
    for field in ('new_primary_method_groups', 'new_diagnostic_method_groups', 'new_completion_credit'):
        assert scope[field] == 0
    for path, row in scope['bindings'].items():
        check_row(HERE / path, row)
        count += 1
    maintenance = (HERE / 'reviews/mass_maintenance_review.md').read_text()
    assert '/root/mass_difference' in maintenance
    for path in EXTERNAL:
        assert digest((REPOSITORY / path).read_bytes()) in maintenance
        count += 1
    assert digest((HERE / 'verify_packet.py').read_bytes()) in maintenance
    return count + 1


def check_acceptance():
    record = read_json(HERE / 'acceptance/acceptance_decision.json')
    check_common(record)
    assert record['target_score'] == '809/20' and record['target_established'] is False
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
    result = []
    for index, (program, receipt) in enumerate(PRIMARY):
        completed = subprocess.run(
            [sys.executable, '-I', '-B', str(HERE / program)], cwd=REPOSITORY,
            capture_output=True, text=True, check=True, timeout=600,
        )
        if index == 0:
            assert completed.stdout == (
                'PASS: joined conditional full-current covariance/Gram algebra; source hashes; frozen receipt.\n'
                'No physical endpoint sign, determinant margin, admissible sequence, or completion credit certified.\n'
            )
        else:
            assert json.loads(completed.stdout) == {
                'status': 'exact_receipt_matches', 'joined_exact_method_groups': 1,
                'physical_signed_mass_comparison': False,
            }
        result.append({'program': program, 'receipt': receipt, 'primary_groups': 1,
                       'exit_code': completed.returncode,
                       'stdout_sha256': digest(completed.stdout.encode())})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    options = parser.parse_args()
    assert importlib.metadata.version('sympy') == '1.14.0'
    assert importlib.metadata.version('mpmath') == '1.3.0'
    manifest = check_manifest()
    sources = check_sources()
    assert check_receipts() == 2
    reviews = check_reviews()
    acceptance = check_acceptance()
    replays = replay() if options.replay else []
    assert check_manifest() == manifest and check_sources() == sources
    assert check_receipts() == 2 and check_reviews() == reviews and check_acceptance() == acceptance
    print(json.dumps({
        'passed': True, 'input_commit': INPUT, 'input_tree': TREE,
        'frozen_packet_files': len(manifest['files']), **sources,
        'review_bindings': reviews, 'acceptance_bindings': acceptance,
        'primary_scientific_method_groups': 2, 'new_diagnostic_method_groups': 0,
        'distinct_primary_analytic_reviews': 2, 'scope_review_contributions_disclosed': True,
        'replays': replays, 'all_replays_read_only': True,
        'conditional_current_normalized_gram_bound_proved': True,
        'complete_two_mass_source_polynomial_identity_proved': True,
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
