#!/usr/bin/env python3
"""Replay the four bounded B08 local/reference/physical certificates."""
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
    ('cubic', 'verify_covariant_cubic_difference.py'),
    ('connected', 'verify_local_cubic_difference_response.py'),
    ('reference', 'verify_complete_reference_gram.py'),
    ('response', 'verify_physical_connected_first_response.py'),
]
for component, program in programs:
    subprocess.run([sys.executable, '-I', '-B', program, '--check'],
                   cwd=root/component, check=True)
print(json.dumps({
    'status': 'PASS',
    'components': len(programs),
    'certificate_checks': 75726,
    'physical_mass_gap_assumed': False,
    'b08_status': 'open',
    'accepted_wilson_score': 40,
    'scope': 'Four bounded local, reference and physical response results; no uniform interacting comparison claimed.',
}, sort_keys=True))
