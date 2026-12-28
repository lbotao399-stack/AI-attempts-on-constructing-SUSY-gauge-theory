"""Run only the packet's exact CPU controls; standard library only."""
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    for name in ['verify_local_kernel.py', 'verify_center_geometry.py',
                 'verify_contact_copies.py', 'verify_copy_budget.py']:
        result = subprocess.run([sys.executable, '-I', '-B', str(root/name)],
                                text=True, capture_output=True)
        print('COMMAND:', 'python3 -I -B', name)
        print(result.stdout, end='')
        if result.stderr:
            print(result.stderr, end='', file=sys.stderr)
        if result.returncode:
            raise SystemExit(result.returncode)
    print('PASS: all P08 exact CPU controls')
    print('No physical gauge quadrature, GPU execution, Lean build or all-scale certification.')


if __name__ == '__main__':
    main()
