"""Check the four compact one-history margins and the weighted Haar identities."""
import argparse
from fractions import Fraction
import json
from math import factorial
from pathlib import Path
import runpy
import subprocess


COMMIT = 'd43738025b4c6b7a4e8691e8e89e557bfacc2a07'
SOURCE = 'n1/research/november_b08_ward_sign_20261202/'
INPUTS = ('verify_wide_negative_thermal.py', 'verify_compact_negative_thermal.py',
          'compact_uniform_matrix_receipt.jsonl')


def pinned_file(name):
    return subprocess.check_output(['git', 'show', f'{COMMIT}:{SOURCE}{name}'],
                                   cwd=Path(__file__).resolve().parent)


def check_margins(matrix):
    def endpoints(x):
        lo, hi, den = x
        assert den > 0 and lo <= hi
        return Fraction(lo, den), Fraction(hi, den)
    (dp, qp), (dm, qm) = [[endpoints(entry) for entry in row] for row in matrix]
    floors = (-dp[1], -dm[1], dp[0]-2*qp[1], 2*qm[0]-dm[1])
    limits = (Fraction(2, 3), Fraction(2, 3), Fraction(2, 5), Fraction(2, 5))
    assert all(value > limit for value, limit in zip(floors, limits))
    assert qp[1] < Fraction(2, 3)*dp[0]
    assert qm[0] > Fraction(1, 5)*dm[1]
    return floors


def compact(source_dir):
    # Run the two pinned prefix programs on their unmodified bytes. The
    # all-period interval calculation supplies the four frozen tail boxes.
    for name in INPUTS:
        actual = (source_dir/name).read_bytes()
        if actual != pinned_file(name):
            raise ValueError(f'Source differs from {COMMIT}: {name}')
    donor = runpy.run_path(str(source_dir/INPUTS[1]))
    source = donor['load_source'](source_dir)
    prefix = []
    for period in range(36, 96, 3):
        rows = donor['compact_rows'](period, source)
        assert all(p.lo > 0 for p, _, _ in rows)
        matrix = [[(x/p).decimal_enclosure() for x in (d, q)] for p, d, q in rows]
        prefix.append(check_margins(matrix))
    tail = []
    bounds = []
    for line in (source_dir/INPUTS[2]).read_text().splitlines():
        data = json.loads(line)
        assert all(row[0][0] > 0 for row in data['rows'])
        bounds.append((data['minimum_period'], data['maximum_period']))
        tail.append(check_margins(data['matrix']))
    assert bounds == [(96,128), (128,192), (192,384), (384,None)]
    for name, boxes in [('prefix', prefix), ('tail', tail)]:
        floors = [min(column) * 10**12 for column in zip(*boxes)]
        assert all(f.denominator == 1 for f in floors)
        print(name, len(boxes), 'lower bounds times 10^12:', *(int(f) for f in floors))


def algebra():
    from itertools import product
    for d, q, e, u in product(range(-4, 5), repeat=4):
        assert 2*(d*u-e*q) == -((-d)*(2*u-e)+(-e)*(d-2*q))
    # Weighted radial divergence in the original T_j=-i sigma_j/2 basis.
    for s in map(Fraction, range(16)):
        h = s/(3*(s+4))
        for j in range(-16, 17):
            x = Fraction(j,16)
            div = (Fraction(1,3)-h*x)*(3*x-s*(1-x*x)) + h*(1-x*x)
            assert x-div == s/(s+4)+s*h*(1-x)*(1-x*x)
    for k in range(12, 121):
        assert 4*(k+1) <= 2**((k+1)//2)
        strength = Fraction(k,8)
        assert strength**k/factorial(k) < Fraction(1, 2**k)
        assert strength/(k+1)/(1-strength/(k+2)) < 1
    print('6561 Ward identities, 528 one-link identities and 109 degree bounds passed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-dir', type=Path, help='directory with the three pinned PR 292 inputs')
    args = parser.parse_args()
    algebra()
    if args.source_dir is not None:
        compact(args.source_dir)
