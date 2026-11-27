#!/usr/bin/env python3
"""Verify exact packet bytes and replay the three frozen B08 certificates."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', required=True)
    parser.parse_args()
    manifest = json.loads((HERE / 'file_manifest.json').read_text())
    for entry in manifest['files']:
        path = HERE / entry['path']
        if not path.resolve().is_relative_to(HERE):
            raise AssertionError('Manifest path escapes the packet: ' + entry['path'])
        content = path.read_bytes()
        assert len(content) == entry['bytes'], entry['path']
        assert hashlib.sha256(content).hexdigest() == entry['sha256'], entry['path']
        assert hashlib.sha1(b'blob ' + str(len(content)).encode('ascii')
                            + b'\0' + content).hexdigest() == entry['git_blob'], entry['path']
    print('PASS: ' + str(len(manifest['files'])) + ' frozen packet files.', flush=True)
    for folder, program in (
        ('domain', 'verify_original_ward_running_domains.py'),
        ('signal', 'verify_full_physical_chi_faithfulness.py'),
        ('response', 'verify_polynomial_full_current_response.py'),
    ):
        subprocess.run([sys.executable, '-I', '-B', program, '--check'],
                       cwd=HERE / folder, check=True)
    print('PASS: three complete finite certificates; original B08 remains open.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
