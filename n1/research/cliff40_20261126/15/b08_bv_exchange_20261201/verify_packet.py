#!/usr/bin/env python3
"""Read-only frozen-byte and exact algebra gate for this research packet."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[4]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    manifest = json.loads((PACKET / 'verification_manifest.json').read_text())
    expected = {item['path'] for item in manifest['files']}
    actual = {
        p.relative_to(PACKET).as_posix() for p in PACKET.rglob('*')
        if p.is_file() and p.name != 'verification_manifest.json'
    }
    assert actual == expected, ('packet file set', sorted(actual ^ expected))
    for item in manifest['files']:
        data = (PACKET / item['path']).read_bytes()
        assert len(data) == item['bytes'], item['path']
        assert hashlib.sha256(data).hexdigest() == item['sha256'], item['path']
    provenance = json.loads((PACKET / 'input_provenance.json').read_text())
    for item in provenance['sources']:
        data = (ROOT / item['path']).read_bytes()
        actual_blob = hashlib.sha1(
            b'blob ' + str(len(data)).encode() + b'\0' + data
        ).hexdigest()
        assert actual_blob == item['git_blob'], item['path']
        assert len(data) == item['bytes'], item['path']
    replays = []
    if args.replay:
        for item in manifest['programs']:
            result = subprocess.run(
                [sys.executable, '-I', '-B', str(PACKET / item['path'])],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            if result.returncode:
                raise RuntimeError(item['path'] + '\n' + result.stdout + result.stderr)
            report = json.loads(result.stdout)
            assert report['status'] == 'passed', item['path']
            replays.append({
                'program': item['path'], 'exit_code': result.returncode,
                'primary_groups': item['primary_groups'], 'result': report,
            })
    print(json.dumps({
        'status': 'passed',
        'input_commit': provenance['input_commit'],
        'frozen_files': len(expected),
        'byte_exact_original_sources': len(provenance['sources']),
        'primary_groups': sum(item['primary_groups'] for item in manifest['programs']),
        'replays': replays,
        'new_completion_credit': '0',
        'reviewed_score': '1011/25',
        'physical_signed_anchor_established': False,
        'physical_same_mass_margin_established': False,
        'admissible_residual_sequence_established': False,
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
