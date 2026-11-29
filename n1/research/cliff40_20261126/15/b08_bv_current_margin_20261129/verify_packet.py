#!/usr/bin/env python3
"""Check frozen provenance and replay the declared original-current calculations."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
INPUT = 'de25a119e610177b1b97456b57e6f7380c62cc61'
TREE = '0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def verify_bytes(manifest):
    assert manifest['input_commit'] == INPUT and manifest['input_tree'] == TREE
    assert manifest['reviewed_score'] == '1011/25'
    assert manifest['completion_credit_claimed'] == '0'
    assert not manifest['physical_signed_centers_evaluated']
    assert not manifest['physical_current_margin_proved']
    assert not manifest['tuned_family_constructed']
    expected = {row['path'] for row in manifest['files']}
    actual = {file.relative_to(ROOT).as_posix() for file in ROOT.rglob('*')
              if file.is_file() and '__pycache__' not in file.parts
              and file.name != 'verification_manifest.json'}
    assert expected == actual, {'unbound': sorted(actual-expected),
                                'missing': sorted(expected-actual)}
    for row in manifest['files']:
        data = (ROOT/row['path']).read_bytes()
        assert len(data) == row['bytes'], row['path']
        assert digest(data) == row['sha256'], row['path']
        assert git_blob(data) == row['git_blob'], row['path']
    acceptance = json.loads((ROOT/'acceptance/acceptance_decision.json').read_text())
    for row in acceptance['reviewed_files']:
        assert digest((ROOT/row['path']).read_bytes()) == row['sha256'], row['path']
    for row in manifest['analytic_review_bindings']:
        assert row['sha256'] in (ROOT/row['review_file']).read_text(), row['review_file']
        assert digest((ROOT/row['reviewed_file']).read_bytes()) == row['sha256'], row['reviewed_file']
    provenance = json.loads((ROOT/'input_provenance.json').read_text())
    assert provenance['input_commit'] == INPUT and provenance['input_tree'] == TREE
    for row in provenance['sources']:
        data = (ROOT/row['local_path']).read_bytes()
        assert digest(data) == row['sha256'], row['local_path']
        assert git_blob(data) == row['git_blob'], row['local_path']
    checked_originals = 0
    for ancestor in ROOT.parents:
        if (ancestor/'n1/research/cliff40_20261126/15').is_dir():
            for row in provenance['sources']:
                data = (ancestor/row['repository_path']).read_bytes()
                assert digest(data) == row['sha256'], row['repository_path']
                assert git_blob(data) == row['git_blob'], row['repository_path']
                checked_originals += 1
            break
    return {'bound_packet_files': len(expected),
            'acceptance_hash_bindings': len(acceptance['reviewed_files']),
            'distinct_analytic_review_bindings': len(manifest['analytic_review_bindings']),
            'bound_original_input_copies': len(provenance['sources']),
            'original_repository_files_checked': checked_originals}


def replay(specification):
    process = subprocess.run([sys.executable, '-I', '-B', str(ROOT/specification['script'])],
                             cwd=ROOT, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, check=False)
    if process.returncode:
        raise AssertionError({'script': specification['script'],
                              'stdout_tail': process.stdout[-4000:],
                              'stderr_tail': process.stderr[-4000:]})
    certificate = json.loads((ROOT/specification['certificate']).read_text())
    count = certificate[specification.get('certificate_count_key', specification['count_key'])]
    if isinstance(count, list):
        count = len(count)
    assert count == specification['groups']
    if specification.get('stdout_is_json', True):
        result = json.loads(process.stdout)
        assert result[specification['count_key']] == specification['groups']
        if specification.get('stdout_is_full_certificate', True):
            assert result == certificate, specification['script']
    else:
        assert process.stdout.strip() == specification['expected_stdout'], specification['script']
    return {'script': specification['script'],
            'declared_groups_passed': specification['groups'],
            'scientific_groups_passed': specification['scientific_groups']}


def replay_review(specification):
    process = subprocess.run([sys.executable, '-I', '-B', str(ROOT/specification['script'])],
                             cwd=ROOT, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, check=False)
    assert process.returncode == 0, {
        'review': specification['script'], 'stderr': process.stderr[-4000:]}
    result = json.loads(process.stdout)
    if 'passed' in result:
        assert result['passed'] is True, specification['script']
    if 'certificate' in specification:
        assert result == json.loads((ROOT/specification['certificate']).read_text()), specification['script']
    assert 'passed' in result or 'certificate' in specification
    return {'script': specification['script'], 'passed': True,
            'additional_primary_groups': 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    manifest = json.loads((ROOT/'verification_manifest.json').read_text())
    result = {'status': 'passed', 'input_commit': INPUT,
              'packet_provenance_groups_passed': 2,
              'provenance': verify_bytes(manifest),
              'original_physical_signed_centers_evaluated': 0,
              'physical_current_margin_proved': False,
              'tuned_family_constructed': False,
              'completion_credit': '0', 'reviewed_score': '1011/25'}
    if args.replay:
        with ThreadPoolExecutor(max_workers=2) as executor:
            result['primary_replays'] = list(executor.map(replay, manifest['replays']))
        result['declared_primary_groups_passed'] = sum(
            item['declared_groups_passed'] for item in result['primary_replays'])
        result['scientific_method_groups_passed'] = sum(
            item['scientific_groups_passed'] for item in result['primary_replays'])
        assert result['declared_primary_groups_passed'] == manifest['declared_primary_groups']
        assert result['scientific_method_groups_passed'] == manifest['scientific_method_groups']
        result['independent_review_replays'] = [replay_review(item)
                                              for item in manifest.get('review_replays', [])]
        assert result['provenance'] == verify_bytes(manifest), 'read-only replay changed frozen files'
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
