#!/usr/bin/env python3
"""Replay four bounded B08 certificates without rewriting any artifact."""
from pathlib import Path
import argparse
import json
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true', required=True)
parser.parse_args()
root = Path(__file__).resolve().parent
programs = [
    ('strictness', 'verify_full_ward_defect_adjoint.py'),
    ('gram', 'verify_physical_defect_gram.py'),
    ('saturation', 'verify_spacetime_two_jet_sources.py'),
    ('reference', 'verify_reference_transverse_defect.py'),
]
for component, program in programs:
    subprocess.run([sys.executable, '-I', '-B', program, '--check'],
                   cwd=root/component, check=True)
print(json.dumps({
    'status': 'PASS',
    'components': len(programs),
    'scope': 'Four bounded B08 defect results; B08 open, accepted Wilson score 40.'
}, sort_keys=True))
