#!/usr/bin/env python3
"""Read-only exact bindings and scientific method replay for the PR231 continuation.

Eight finite method groups. No physical origin exclusion, numerator
bracket, actual-current margin or admissible tuning is certified.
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
INPUT = 'a00e789ab1062eeca85dc33fa8f1c42cccb71fce'
TREE = 'dd2d335aa89241f018e3f607e496b88f7d113a50'
WORKFLOW = '.github/workflows/b08-bv-electric-origin-20261129.yml'
PRIMARY = (
    ('analytic/verify_complete_electric_center_pairing.py', 2),
    ('contractions/verify_complete_electric_center_contraction.py', 3),
    ('endpoints/verify_complete_mass_reflection.py', 2),
    ('averaging/verify_complete_vacuum_mean_integration.py', 1),
)
REVIEW_PROGRAMS = ('reviews/review_vacuum_schur_tail.py',)
REQUIRED_REVIEWS = (
    'signed_review_electric_pairing.json',
    'signed_review_electric_contractions.json',
    'root_mass_reflection_review.json',
    'omitted_tail_analytic_review.json',
    'vacuum_mean_analytic_review.json',
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def packet_paths():
    return {path.relative_to(HERE).as_posix() for path in HERE.rglob('*')
            if path.is_file() and '__pycache__' not in path.parts
            and path.suffix != '.pyc' and path.name != 'verification_manifest.json'}


def verify_file_rows(rows):
    assert len({row['path'] for row in rows}) == len(rows)
    for row in rows:
        data = (HERE/row['path']).read_bytes()
        assert len(data) == row['bytes'], row['path']
        assert digest(data) == row['sha256'], row['path']
        assert git_blob(data) == row['git_blob'], row['path']


def verify_original_inputs():
    manifest = read_json(HERE/'input_provenance.json')
    assert manifest['input_commit'] == INPUT and manifest['input_tree'] == TREE
    copies = manifest['source_copies']
    inherited = manifest['inherited_repository_inputs']
    assert len(copies) == 13 and len(inherited) == 8
    paths, blobs = set(), set()
    for row in copies+inherited:
        data = (REPOSITORY/row['repository_path']).read_bytes()
        if 'copy' in row:
            assert data == (HERE/row['copy']).read_bytes(), row['copy']
        assert len(data) == row['bytes'], row['repository_path']
        assert digest(data) == row['sha256'], row['repository_path']
        assert git_blob(data) == row['git_blob'], row['repository_path']
        paths.add(row['repository_path'])
        blobs.add(row['git_blob'])
    protected = manifest['protected_original_files']
    assert len(protected) == 3
    for row in protected:
        data = (REPOSITORY/row['path']).read_bytes()
        assert len(data) == row['bytes'] and digest(data) == row['sha256']
        assert git_blob(data) == row['git_blob'], row['path']
    assert len(paths) == 18 and len(blobs) == 15
    return {'source_copies':len(copies), 'inherited_repository_inputs':len(inherited),
            'original_source_paths':len(paths), 'unique_original_source_blobs':len(blobs),
            'protected_original_files':len(protected)}


def verify_review_bindings():
    count = 0
    for filename in REQUIRED_REVIEWS:
        path = HERE/'reviews'/filename
        record = read_json(path)
        assert record['input_commit'] == INPUT
        assert record['new_completion_credit'] == 0
        assert record['additional_primary_groups'] == 0
        bindings = record.get('bindings', record.get('reviewed_files', []))
        if isinstance(bindings, dict):
            bindings = [{'path':name, 'sha256':sha} for name,sha in bindings.items()]
        for row in bindings:
            bound = (REPOSITORY/row['repository_path']) if 'repository_path' in row else (HERE/row['path'])
            assert '__pycache__' not in bound.parts and bound.suffix != '.pyc'
            assert digest(bound.read_bytes()) == row['sha256'], (filename,str(bound))
            count += 1
        for name,sha in record.get('reviewed_file_sha256', {}).items():
            # Complete packet paths contain a directory; older review-local
            # program/receipt names are bare filenames in this review directory.
            bound = (HERE/name) if '/' in name else (path.parent/name)
            assert digest(bound.read_bytes()) == sha, (filename,name)
            count += 1
        if 'review_document_sha256' in record:
            assert digest(path.with_suffix('.md').read_bytes()) == record['review_document_sha256']
        assert bindings or record.get('reviewed_file_sha256'), filename
    return count


def verify_acceptance():
    decision = read_json(HERE/'acceptance/acceptance_decision.json')
    assert decision['input_commit'] == INPUT and decision['input_tree'] == TREE
    assert decision['reviewed_score'] == '1011/25'
    assert decision['new_completion_credit'] == 0
    assert decision['primary_scientific_method_groups'] == 8
    for key in ('physical_current_margin_certified', 'physical_origin_exclusion_certified',
                'physical_numerator_endpoints_established', 'physical_tuning_certified'):
        assert decision[key] is False, key
    for row in decision['bindings']:
        bound = (REPOSITORY/row['repository_path']) if 'repository_path' in row else (HERE/row['path'])
        assert digest(bound.read_bytes()) == row['sha256'], str(bound)
    canonical = read_json(HERE/'acceptance/canonical_input_audit.json')
    assert canonical['atomic_leaves'] == 86
    assert canonical['route_totals'] == {
        'native_original':'25', 'native_corners':'26', 'wilson_majorana':'1011/25'}
    assert canonical['input_copies_checked'] == 13
    assert canonical['inherited_repository_inputs_checked'] == 8
    assert canonical['criteria_changed'] is False and canonical['ledger_unchanged'] is True
    return len(decision['bindings'])


def verify_declared_science():
    analytic = read_json(HERE/'analytic/complete_electric_center_pairing_receipt.json')
    contraction = read_json(HERE/'contractions/complete_electric_center_contraction_certificate.json')
    endpoints = read_json(HERE/'endpoints/mass_reflection_receipt.json')
    averaging = read_json(HERE/'averaging/vacuum_mean_integration_receipt.json')
    assert analytic['primary_method_groups'] == 2
    assert contraction['primary_verification_groups'] == 3
    assert endpoints['exact_method_groups'] == 2
    assert averaging['primary_exact_method_groups'] == 1
    assert len(analytic['groups']) == 2 and all(row['passed'] for row in analytic['groups'])
    conditional = contraction['conditional_character_certificate']
    assert conditional['vacuum_selected_signs'] == 497662
    assert conditional['complete_physical_centers_evaluated'] is False
    assert conditional['strict_dyadic_bounds'][
        'vacuum_schur_coefficient_divided_by_squared_finite_vacuum_mean'] == ['2^495605','2^495609']
    assert averaging['conditional_interval'][
        'vacuum_mean_relative_deficit_strict_binary_endpoints'] == [-811,-810]
    assert averaging['physical_signed_centers_evaluated'] == 0
    assert averaging['physical_origin_exclusion_certified'] is False
    assert averaging['actual_c2_normalization_replaced'] is False
    for row in (analytic,contraction,endpoints,averaging):
        assert row['passed'] is True


def run_program(relative):
    result = subprocess.run([sys.executable,'-I','-B',str(HERE/relative)],
                            cwd=REPOSITORY,text=True,capture_output=True,check=False)
    if result.returncode:
        raise RuntimeError(relative+' failed\n'+result.stdout+'\n'+result.stderr)
    parsed = json.loads(result.stdout)
    assert parsed.get('passed') is True or parsed.get('status') == 'passed', relative
    return parsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    manifest = read_json(HERE/'verification_manifest.json')
    assert manifest['input_commit'] == INPUT and manifest['input_tree'] == TREE
    assert manifest['reviewed_score'] == '1011/25' and manifest['new_completion_credit'] == 0
    rows = manifest['files']
    assert packet_paths() == {row['path'] for row in rows}
    verify_file_rows(rows)
    assert digest((REPOSITORY/WORKFLOW).read_bytes()) == manifest['workflow_sha256']
    original = verify_original_inputs()
    reviews = verify_review_bindings()
    acceptance = verify_acceptance()
    verify_declared_science()
    primary, independent = [], []
    if args.replay:
        assert importlib.metadata.version('sympy') == '1.14.0'
        assert importlib.metadata.version('mpmath') == '1.3.0'
        for path,count in PRIMARY:
            run_program(path)
            primary.append({'program':path,'exact_method_groups':count,'passed':True})
        for path in REVIEW_PROGRAMS:
            run_program(path)
            independent.append({'program':path,'additional_primary_groups':0,'passed':True})
        verify_file_rows(rows)
        assert packet_paths() == {row['path'] for row in rows}
        verify_original_inputs()
        assert digest((REPOSITORY/WORKFLOW).read_bytes()) == manifest['workflow_sha256']
    print(json.dumps({
        'status':'passed', 'input_commit':INPUT, 'input_tree':TREE,
        'bound_packet_files':len(rows), 'original_inputs':original,
        'independent_analytic_hash_bindings':reviews,
        'acceptance_hash_bindings':acceptance,
        'declared_primary_method_groups':8,
        'replayed_primary_method_groups':sum(row['exact_method_groups'] for row in primary),
        'primary_replays':primary, 'independent_review_replays':independent,
        'physical_current_margin_certified':False,
        'physical_origin_exclusion_certified':False,
        'physical_numerator_endpoints_established':False,
        'physical_tuning_certified':False,
        'reviewed_score':'1011/25', 'new_completion_credit':0,
    },indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
