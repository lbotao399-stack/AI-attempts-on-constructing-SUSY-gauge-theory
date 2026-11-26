#!/usr/bin/env python3
"""Replay the three bounded B08 signal certificates without rewriting them."""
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
    ('determinant', 'verify_physical_current_discrete_wronskian.py'),
    ('saturation', 'verify_third_mass_response.py'),
    ('reference', 'verify_reference_mass_jets.py'),
]
for component, program in programs:
    subprocess.run([sys.executable, '-I', '-B', program, '--check'],
                   cwd=root/component, check=True)
print(json.dumps({
    'status': 'PASS',
    'components': len(programs),
    'scope': 'Three bounded B08 signal results; B08 open, accepted Wilson score 40.'
}, sort_keys=True))
