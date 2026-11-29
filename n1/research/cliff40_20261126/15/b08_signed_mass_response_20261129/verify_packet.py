#!/usr/bin/env python3
"""Replay only the declared finite statements and integrity checks."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
PROOF_HASH = '8ccbda402590133d9c6c2597d7f8f69e6a299edbd6c1ed6aadaf31acaa06fab2'
RESPONSE_HASH = '4169497dcc5505eb419bbf17be8fee37565f5ce734b32d96a77642eaec9c1fcf'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    records = 0
    unique_paths = set()
    uncached = []
    for relative in (
        'acceptance/source_registry.json',
        'acceptance/mass_response_source_registry.json',
        'acceptance/good_event_source_registry.json',
        'mass_response/source_registry.json',
    ):
        registry = ROOT / relative
        for record in json.loads(registry.read_text())['sources']:
            if 'local_path' not in record:
                uncached.append({'repository_path': record['repository_path'],
                                 'git_blob': record['git_blob'],
                                 'scope': 'Recorded pinned source; no local-byte replay claimed for this registry entry'})
                continue
            path = (registry.parent / record['local_path']).resolve()
            assert path.is_relative_to(ROOT), str(path)
            content = path.read_bytes()
            assert len(content) == record['bytes'], record['repository_path']
            assert digest(path) == record['sha256'], record['repository_path']
            blob = hashlib.sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest()
            assert blob == record['git_blob'], record['repository_path']
            unique_paths.add(str(path.relative_to(ROOT)))
            records += 1
    return {'verified_cached_source_records': records,
            'distinct_cached_source_files': len(unique_paths),
            'recorded_source_pins_without_local_replay': uncached}


def review_bindings():
    assert digest(ROOT / 'original_cut_mass_response.md') == PROOF_HASH
    assert digest(ROOT / 'mass_response/complete_integrated_mass_response.md') == RESPONSE_HASH
    main_reviews = [
        'signed_cut/review_original_cut_mass_response.md',
        'acceptance/good_event_and_density_review.md',
        'mass_response/review_main_integrated_scope.md',
        'acceptance/whole_packet_acceptance_review.md',
    ]
    for name in main_reviews:
        assert PROOF_HASH in (ROOT / name).read_text(), name
    for name in [
        'signed_cut/review_complete_integrated_response.md',
        'acceptance/whole_packet_acceptance_review.md',
    ]:
        assert RESPONSE_HASH in (ROOT / name).read_text(), name
    return {'main_proof_review_bindings': len(main_reviews),
            'integrated_response_review_bindings': 2,
            'reviews_are_internal_AI': True}


def manifest():
    document = json.loads((ROOT / 'verification_manifest.json').read_text())
    assert document['input_commit'] == '6e6b8a885167a7d4005d531344b4b8f713c34380'
    assert document['new_completion_credit'] == '0'
    for record in document['files']:
        path = ROOT / record['path']
        assert digest(path) == record['sha256'], record['path']
        assert path.stat().st_size == record['bytes'], record['path']
    return {'manifest_files_verified': len(document['files'])}


def replay():
    checks = [
        ('verify_original_cut_response.py', 'original_cut_response_checks.json',
         'exact_scientific_groups', 4),
        ('signed_cut/independent_separated_response_audit.py',
         'signed_cut/independent_separated_response_audit.json', 'review_group_count', 3),
        ('acceptance/verify_original_good_event_cubes.py',
         'acceptance/original_good_event_cube_checks.json', 'exact_scientific_groups_passed', 3),
    ]
    output = []
    for script, receipt, key, expected in checks:
        result = subprocess.run([sys.executable, '-I', '-B', str(ROOT / script)],
                                cwd=ROOT, text=True, capture_output=True, check=False)
        if result.returncode:
            raise RuntimeError(script + '\n' + result.stdout + '\n' + result.stderr)
        data = json.loads((ROOT / receipt).read_text())
        assert data[key] == expected, script
        output.append({'script': script, 'declared_exact_groups': expected,
                       'exit_code': result.returncode, 'receipt_sha256': digest(ROOT / receipt)})
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--output', type=Path, default=ROOT / 'verification_receipt.json')
    options = parser.parse_args()
    result = {'input_commit': '6e6b8a885167a7d4005d531344b4b8f713c34380',
              'proof_sha256': PROOF_HASH, 'response_sha256': RESPONSE_HASH,
              'integrity_before': manifest(), 'source_integrity': sources(),
              'review_bindings': review_bindings()}
    if options.replay:
        result['exact_replays'] = replay()
        result['primary_scientific_groups_passed'] = 4
        result['independent_review_groups_passed'] = 6
    result['integrity_after'] = manifest()
    result['scope'] = {'physical_integral_evaluated': False,
                       'integrated_numerator_sign_proved': False,
                       'actual_tuned_sequence_proved': False,
                       'new_completion_credit': '0',
                       'unchanged_input_score': '1011/25 = 40.44'}
    options.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
