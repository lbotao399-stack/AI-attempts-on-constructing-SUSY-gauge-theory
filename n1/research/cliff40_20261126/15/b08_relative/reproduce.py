#!/usr/bin/env python3
"""Replay the four bounded B08 continuation certificates."""
from pathlib import Path
import argparse
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true', required=True)
parser.parse_args()
root = Path(__file__).resolve().parent
checks = [
    ('free_gram', 'verify_thermal_gram_bounds.py'),
    ('relative', 'verify_relative_gaussian_response.py'),
    ('ward', 'verify_complete_ward_remainder.py'),
    ('determinant', 'verify_thermal_alignment_obstruction.py'),
]
for directory, program in checks:
    subprocess.run([sys.executable, '-I', '-B', program, '--check'],
                   cwd=root / directory, check=True)
print('PASS: all four bounded mathematical certificates; B08 remains open, Wilson score 40.')
