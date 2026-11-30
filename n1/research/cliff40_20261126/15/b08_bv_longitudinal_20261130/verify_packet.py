#!/usr/bin/env python3
"""Read-only exact gate for the complete signed longitudinal continuation.

Three joined primary method groups; zero physical tuning credit.
The mutable generated research index is checked separately on a full tree.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REPOSITORY=HERE.parents[4]
INPUT='af8a1738822ea8644907c49dd702af12c2b6bfbd'
TREE='79076ace0d981f7d9a7781f6158e2f14146f4d9a'
EXTERNAL=(
    '.github/workflows/b08-bv-longitudinal-20261130.yml',
    '.github/workflows/b08-bv-variational-20261130.yml',
    'docs/maintenance/research_index.py')
PRIMARY=(
    ('parity/verify_complete_physical_parity_resolution.py',
     'parity/complete_physical_parity_resolution_certificate.json'),
    ('spectral/verify_complete_longitudinal_spectral_covariance.py',
     'spectral/complete_longitudinal_spectral_covariance_receipt.json'),
    ('haar/verify_complete_joint_center_longitudinal_pairing.py',
     'haar/complete_joint_center_longitudinal_pairing_receipt.json'))
REVIEW_PROGRAMS=(
    'reviews/verify_longitudinal_rows_haar_review.py',
    'reviews/verify_signed_scope_spectral_review.py')
PROTECTED={
    'n1/milestones/ledger.json':'907edb7ca9bf348b5ca547bb87503470527a657d',
    'n1/milestones/B08_refinement_1_5.md':'1628fa0e681cff975e6491bd3547c0bd7790a360',
    'coordination/assessment.json':'378c320d152b09b8a3c6e5e20277fe6c76e2510b'}


def read_json(path):
    return json.loads(path.read_text())


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def packet_paths():
    return {path.relative_to(HERE).as_posix() for path in HERE.rglob('*')
            if path.is_file() and '__pycache__' not in path.parts and path.suffix!='.pyc'
            and path.relative_to(HERE).as_posix()!='verification_manifest.json'}


def check_row(path,row):
    raw=path.read_bytes()
    if isinstance(row,str):
        assert digest(raw)==row, str(path)
    else:
        assert digest(raw)==row['sha256'], str(path)
        if 'bytes' in row:
            assert len(raw)==row['bytes'], str(path)
        if 'git_blob' in row:
            assert blob(raw)==row['git_blob'], str(path)
    return raw


def check_manifest():
    record=read_json(HERE/'verification_manifest.json')
    assert record['input_commit']==INPUT and record['input_tree']==TREE
    assert record['primary_scientific_method_groups']==3
    assert record['new_diagnostic_method_groups']==0 and record['new_completion_credit']==0
    rows=record['files']
    assert len({row['path'] for row in rows})==len(rows)
    assert packet_paths()=={row['path'] for row in rows}
    for row in rows:
        check_row(HERE/row['path'],row)
    external=record['external_repository_files']
    assert len(external)==3 and {row['repository_path'] for row in external}==set(EXTERNAL)
    for row in external:
        check_row(REPOSITORY/row['repository_path'],row)
    assert blob((REPOSITORY/EXTERNAL[2]).read_bytes())=='70243668d5722edf9e7b4619456a37fcbf0571f8'
    assert record['generated_index_checked_separately'] is True
    assert record['historical_variational_replay_commit']==INPUT
    for field in ('actual_current_normalized_covariance_bound_certified',
                  'physical_numerator_endpoints_established','physical_determinant_margin_certified',
                  'original_admissible_small_ratio_sequence_certified','physical_tuning_certified'):
        assert record[field] is False
    return record


def check_sources():
    record=read_json(HERE/'input_provenance.json')
    assert record['input_commit']==INPUT and record['input_tree']==TREE
    copies,refs=record['source_copies'],record['inherited_repository_inputs']
    assert len(copies)==16 and len(refs)==11
    paths,blobs=set(),set()
    for row in copies+refs:
        raw=check_row(REPOSITORY/row['repository_path'],row)
        if 'copy' in row:
            assert raw==(HERE/row['copy']).read_bytes(), row['copy']
        paths.add(row['repository_path'])
        blobs.add(row['git_blob'])
    assert len(paths)==record['original_source_paths']==24
    assert len(blobs)==record['unique_original_source_blobs']==20
    assert record['complete_input_tree_leaves']==4516
    assert len(record['component_source_declarations'])==30
    assert {row['path']:row['git_blob'] for row in record['protected_original_files']}==PROTECTED
    for row in record['protected_original_files']:
        check_row(REPOSITORY/row['path'],row)
    assert record['direct_ward']=={'pr':227,'head':'9696f48a5e17299b1bb838ff9c895072f864f1db',
      'branch':'work/149-adjoint-force-20261129','changed':False}
    assert record['original_physical_source_replaced'] is False
    assert record['actual_c2_normalization_replaced'] is False
    return {'source_copies':16,'inherited_repository_inputs':11,'component_source_declarations':30,
      'distinct_original_paths':24,'distinct_original_blobs':20,'protected_original_files':3}


def primary_groups(record):
    values=[record[field] for field in ('primary_scientific_method_groups','primary_exact_method_groups',
            'new_primary_method_groups') if field in record]
    assert values and set(values)=={1}
    return 1


def check_receipts():
    parity,spectral,haar=[read_json(HERE/receipt) for _,receipt in PRIMARY]
    for record in (parity,spectral,haar):
        assert record['input_commit']==INPUT and record['input_tree']==TREE
        assert primary_groups(record)==1
        assert record.get('new_completion_credit',record.get('completion_credit'))==0
    assert digest((HERE/'parity/complete_physical_parity_resolution.md').read_bytes())==parity['proof_sha256']
    assert digest((HERE/'parity/source_registry.json').read_bytes())==parity['source_registry_sha256']
    assert parity['complete_pinned_inputs']==6
    assert parity['canonical_checks']['canonical_source_monomials']==4096
    assert parity['canonical_checks']['full_fock_dimension']==64
    assert parity['complete_spinor_checks']['physical_mixed_center_cancelled'] is False
    for field in ('actual_current_normalized_covariance_bound','actual_determinant_margin',
                  'actual_signed_endpoint','original_admissible_small_ratio_sequence'):
        assert parity[field] is False
    for path,row in spectral['artifacts'].items():
        check_row(HERE/'spectral'/path,row)
    assert len(spectral['sources'])==10
    algebra=spectral['complete_history_algebra']
    for field in ('original_c2_includes_independent_equal_gap_weight',
                  'generic_antisymmetrization_and_nonsingular_kernel',
                  'complete_local_gamma_covariance_retained','all_four_history_sign_channels_retained',
                  'original_Gplus_over_c2_factor_retained','weighted_polynomial_mismatch_is_distinct_covariance',
                  'same_mass_determinant_identity_off_zero'):
        assert algebra[field] is True
    assert algebra['physical_sign_or_margin_assigned'] is False
    assert spectral['direct_Ward_and_ledger_changed'] is False
    for field,path in [('proof','haar/complete_joint_center_longitudinal_pairing.md'),
                       ('verifier','haar/verify_complete_joint_center_longitudinal_pairing.py'),
                       ('provenance','haar/source_provenance.json')]:
        check_row(HERE/path,haar[field])
    assert haar['passed'] is True and haar['ward_and_ledger_unchanged'] is True
    joint=haar['complete_joint_center_longitudinal_group']['complete_source_rows_and_joint_center_orbit']
    assert joint['exact_Wilson_sinh_difference_coefficient']=='1/2'
    assert joint['exact_joint_character_difference_coefficient']=='1/4'
    assert joint['symmetric_and_antisymmetric_integrals_equal_by_first_history_change'] is True
    for field in ('actual_current_normalized_covariance_bound_certified','physical_signed_Pfaffian_integral_evaluated',
                  'same_mass_signed_endpoint_bracket_certified','possible_zero_set_determinant_margin_certified',
                  'original_admissible_small_ratio_sequence_certified'):
        assert haar[field] is False
    return 3


def check_reviews():
    count=0
    haar=read_json(HERE/'reviews/longitudinal_rows_haar_review.json')
    assert '/root/longitudinal_rows' in haar['reviewer'] and haar['reviewer_authored_component'] is False
    assert haar['primary_scientific_method_groups_added_by_review']==0 and haar['new_completion_credit']==0
    assert haar['passed'] is True
    for path,row in haar['artifacts'].items():
        check_row(HERE/path,row)
        count+=1
    contributor=read_json(HERE/'reviews/signed_scope_spectral_review.json')
    assert '/root/signed_scope' in contributor['reviewer']
    assert 'Contributor verification' in contributor['attribution']
    assert contributor['additional_primary_method_groups']==0 and contributor['completion_credit']==0
    assert contributor['status']=='PASS'
    for path,row in contributor['bindings'].items():
        check_row(HERE/path,row)
        count+=1
    scope=read_json(HERE/'reviews/center_parity_spectral_scope.json')
    assert scope['input_commit']==INPUT and scope['input_tree']==TREE
    assert '/root/center_character' in scope['reviewer']
    assert scope['author_independent_analytic_review'] is True
    assert scope['new_completion_credit']==0 and scope['additional_primary_method_groups']==0
    for path,row in scope['bindings'].items():
        check_row(HERE/path,row)
        count+=1
    assert {'parity','spectral'}==set(scope['reviewed_components'])
    for record in (haar,contributor):
        assert record['input_commit']==INPUT and record['input_tree']==TREE
    maintenance=(HERE/'reviews/center_maintenance_scope.md').read_text()
    assert '/root/center_character' in maintenance
    for path in EXTERNAL:
        assert digest((REPOSITORY/path).read_bytes()) in maintenance
        count+=1
    assert digest((HERE/'maintenance/replay_frozen_variational.py').read_bytes()) in maintenance
    return count+1


def check_acceptance():
    record=read_json(HERE/'acceptance/acceptance_decision.json')
    assert record['input_commit']==INPUT and record['input_tree']==TREE
    assert record['reviewed_score']=='1011/25' and record['new_completion_credit']==0
    assert record['primary_scientific_method_groups']==3
    for field in ('physical_numerator_endpoints_established','physical_determinant_margin_certified',
                  'original_admissible_small_ratio_sequence_certified','physical_tuning_certified',
                  'actual_current_normalized_covariance_bound_certified'):
        assert record[field] is False
    actual=set()
    for row in record['bindings']:
        if 'repository_path' in row:
            check_row(REPOSITORY/row['repository_path'],row)
            actual.add(('repository',row['repository_path']))
        else:
            check_row(HERE/row['path'],row)
            actual.add(('packet',row['path']))
    expected={('packet',path) for path in packet_paths() if path!='acceptance/acceptance_decision.json'}
    expected.update(('repository',path) for path in EXTERNAL)
    assert actual==expected and len(actual)==len(record['bindings'])
    canonical=read_json(HERE/'acceptance/canonical_input_audit.json')
    assert canonical['input_commit']==INPUT and canonical['input_tree']==TREE
    assert canonical['atomic_leaves']==86 and canonical['exact_atomic_weight_sum']=='100'
    assert canonical['route_totals']=={'native_original':'25','native_corners':'26','wilson_majorana':'1011/25'}
    assert canonical['aggregate_provenance_sha256']==digest((HERE/'input_provenance.json').read_bytes())
    for field in ('criteria_changed','ledger_changed','assessment_changed','direct_ward_changed',
                  'bv_qme_and_direct_ward_histories_merged'):
        assert canonical[field] is False
    return len(record['bindings'])


def replay():
    result=[]
    for path,groups in [(program,1) for program,_ in PRIMARY]+[(program,0) for program in REVIEW_PROGRAMS]:
        completed=subprocess.run([sys.executable,'-I','-B',str(HERE/path)],cwd=REPOSITORY,
          capture_output=True,text=True,check=True,timeout=600)
        record=json.loads(completed.stdout)
        if path==PRIMARY[0][0]:
            assert record==read_json(HERE/PRIMARY[0][1])
        elif path==PRIMARY[1][0]:
            assert record['status']=='PASS' and record['mode']=='replay'
        elif path==PRIMARY[2][0]:
            assert record['passed'] is True and record['primary_exact_method_groups']==1
        elif path==REVIEW_PROGRAMS[0]:
            assert record['passed'] is True and record['mode']=='replay' and record['new_primary_groups']==0
        else:
            assert record==read_json(HERE/'reviews/signed_scope_spectral_review.json')
        result.append({'program':path,'primary_groups':groups,'exit_code':completed.returncode,
                       'stdout_sha256':digest(completed.stdout.encode())})
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    options=parser.parse_args()
    assert importlib.metadata.version('sympy')=='1.14.0'
    assert importlib.metadata.version('mpmath')=='1.3.0'
    manifest=check_manifest()
    sources=check_sources()
    assert check_receipts()==3
    review_bindings=check_reviews()
    acceptance_bindings=check_acceptance()
    replays=replay() if options.replay else []
    assert check_manifest()==manifest and check_sources()==sources
    assert check_receipts()==3 and check_reviews()==review_bindings
    assert check_acceptance()==acceptance_bindings
    print(json.dumps({
      'passed':True,'input_commit':INPUT,'input_tree':TREE,'frozen_packet_files':len(manifest['files']),
      **sources,'review_bindings':review_bindings,'acceptance_bindings':acceptance_bindings,
      'primary_scientific_method_groups':3,'new_diagnostic_method_groups':0,
      'distinct_component_scope_reviews':3,'contributor_verification_disclosed':True,
      'replays':replays,'all_replays_read_only':True,
      'complete_physical_parity_transfer_and_source_symmetry_certified':True,
      'complete_current_normalized_longitudinal_identity_certified':True,
      'complete_joint_center_divided_difference_identity_certified':True,
      'all_parity_channels_momenta_contacts_and_both_histories_retained':True,
      'actual_gamma_zero_weighted_history_mismatch_retained':True,
      'actual_current_normalized_covariance_bound_certified':False,
      'physical_numerator_endpoints_established':False,'physical_determinant_margin_certified':False,
      'original_admissible_small_ratio_sequence_certified':False,'physical_tuning_certified':False,
      'reviewed_score':'1011/25=40.44','new_completion_credit':0,
      'direct_ward_and_ledger_unchanged':True,'existing_workstream_pull_request':239,
      'generated_research_index_checked_separately':True,
      'historical_variational_gate_replay_commit':INPUT,
    },indent=2,sort_keys=True))


if __name__=='__main__':
    main()
