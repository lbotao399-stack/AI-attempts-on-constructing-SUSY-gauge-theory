#!/usr/bin/env python3
"""Replay the six exact B08 continuation certificates."""
from pathlib import Path
import argparse
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true', required=True)
parser.parse_args()
root = Path(__file__).resolve().parent
for component, program in [
    ('connected', 'verify_physical_current_joint_domain.py'),
    ('nonlinear', 'verify_complete_nonlinear_source_domain.py'),
    ('saturation', 'verify_physical_current_saturation.py'),
    ('canonical', 'verify_canonical_kernel_transport.py'),
    ('coarse', 'verify_full_coarse_transport.py'),
    ('slope', 'verify_reference_signal_mass_window.py'),
]:
    subprocess.run([sys.executable, '-I', '-B', program, '--check'],
                   cwd=root/component, check=True)
print('PASS: all six bounded B08 certificates; B08 open, accepted Wilson score 40.')
