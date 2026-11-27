#!/usr/bin/env python3
"""Replay the four exact certificates without modifying any packet file.

Use --certificates-only for a file-integrity audit that runs no scientific
verifier. Certificate counts are never multiplied by repeat executions.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parent


def file_hashes(path):
    data = path.read_bytes()
    return {
        'bytes': len(data),
        'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
    }


def audit_files(manifest):
    for entry in manifest['files']:
        path = ROOT / entry['path']
        if not path.resolve().is_relative_to(ROOT):
            raise AssertionError('Path escapes the proof packet: '+entry['path'])
        actual = file_hashes(path)
        for key in ['bytes', 'sha256', 'git_blob']:
            if actual[key] != entry[key]:
                raise AssertionError('Frozen file mismatch: '+entry['path']+' / '+key)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--certificates-only', action='store_true',
                        help='Audit frozen file identities; do not replay scientific verifiers.')
    args = parser.parse_args()
    manifest = json.loads((ROOT/'reproduction_manifest.json').read_text())
    audit_files(manifest)
    results = []
    for component in manifest['components']:
        certificate = json.loads((ROOT/component['certificate']).read_text())
        if certificate['status'] != 'PASS':
            raise AssertionError('Stored certificate is not PASS: '+component['name'])
        if certificate['exact_checks'] != component['exact_checks']:
            raise AssertionError('Declared count mismatch: '+component['name'])
        if not args.certificates_only:
            command = [sys.executable, '-I', '-B', str(ROOT/component['verifier']), '--check']
            completed = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
            if completed.returncode:
                sys.stderr.write(completed.stdout)
                sys.stderr.write(completed.stderr)
                raise SystemExit(completed.returncode)
            observed = json.loads(completed.stdout)
            if observed['status'] != 'PASS' or observed['exact_checks'] != component['exact_checks']:
                raise AssertionError('Read-only replay result mismatch: '+component['name'])
            print(json.dumps({'component': component['name'],
                              'status': 'PASS', 'exact_checks': observed['exact_checks']}), flush=True)
        results.append({'component': component['name'],
                        'declared_certificate_checks': component['exact_checks']})
    audit_files(manifest)
    print(json.dumps({
        'status': 'INTEGRITY_PASS_NO_SCIENTIFIC_REPLAY' if args.certificates_only else 'ALL_FOUR_REPLAYS_PASS',
        'read_only_replays_this_run': 0 if args.certificates_only else len(results),
        'frozen_files_verified': len(manifest['files']),
        'declared_certificate_checks_total': sum(r['declared_certificate_checks'] for r in results),
        'components': results,
        'b08_status': 'open',
        'accepted_wilson_score': 40,
    }, sort_keys=True))


if __name__ == '__main__':
    main()
