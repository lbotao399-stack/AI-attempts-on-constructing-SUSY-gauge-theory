#!/usr/bin/env python3
"""Exact checks for the source-pinned spatial-tilt proof.

The full finite Wilson matrices below are algebra fixtures, not evaluated
Haar integrals. Uniform bounds are established by the accompanying proof.
No numerical approximation is used.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parent
ZERO = (F(0), F(0))
ONE = (F(1), F(0))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scale(a, b):
    return a[0]*b, a[1]*b


def conjugate(a):
    return a[0], -a[1]


def identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def mm(a, b):
    return [[sumg(mul(a[i][k], b[k][j]) for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def sumg(items):
    out = ZERO
    for a in items:
        out = add(out, a)
    return out


def adjoint(a):
    return [[conjugate(a[j][i]) for j in range(len(a))]
            for i in range(len(a[0]))]


def gamma_matrices():
    pauli = [
        [[ZERO, ONE], [ONE, ZERO]],
        [[ZERO, (F(0), F(-1))], [(F(0), F(1)), ZERO]],
        [[ONE, ZERO], [ZERO, (F(-1), F(0))]],
    ]
    out = [[[scale(ONE, 1 if i < 2 else -1) if i == j else ZERO
             for j in range(4)] for i in range(4)]]
    for p in pauli:
        out.append([[p[i % 2][j % 2] if (i < 2) != (j < 2) else ZERO
                     for j in range(4)] for i in range(4)])
    for i, g in enumerate(out):
        assert adjoint(g) == g
        assert mm(g, g) == identity(4)
        for h in out[:i]:
            a, b = mm(g, h), mm(h, g)
            assert all(add(a[r][s], b[r][s]) == ZERO
                       for r in range(4) for s in range(4))
    return out


GAMMA = gamma_matrices()
I3 = [[F(int(i == j)) for j in range(3)] for i in range(3)]
ROTATIONS = [
    [[F(1), F(0), F(0)], [F(0), F(-7, 25), F(-24, 25)],
     [F(0), F(24, 25), F(-7, 25)]],
    [[F(-7, 25), F(0), F(24, 25)], [F(0), F(1), F(0)],
     [F(-24, 25), F(0), F(-7, 25)]],
    [[F(-7, 25), F(-24, 25), F(0)], [F(24, 25), F(-7, 25), F(0)],
     [F(0), F(0), F(1)]],
]
# These are the complete adjoint rotations of rational SU(2) quaternions
# (3/5,4/5,0,0), (3/5,0,4/5,0), and (3/5,0,0,4/5).
for r in ROTATIONS:
    assert [[sum(r[k][i]*r[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)] == I3


def build_wilson(n, mass, background, antiperiodic=True, directions=range(4)):
    sites = list(product(range(n), repeat=4))
    site_number = {x: i for i, x in enumerate(sites)}
    entries = {}

    def insert(i, j, value):
        entries[i, j] = add(entries.get((i, j), ZERO), value)
        if entries[i, j] == ZERO:
            del entries[i, j]

    def link(x, mu):
        if background == "singular_ap":
            if mu == 0 and x[0] == n-1:
                return [[F((-1, -1, 1)[i]) if i == j else F(0)
                         for j in range(3)] for i in range(3)]
            return I3
        return ROTATIONS[(sum((j+1)*x[j] for j in range(4))+mu) % 3]

    for x in sites:
        ix = 12*site_number[x]
        for a in range(12):
            insert(ix+a, ix+a, (mass+4, F(0)))
        for mu in directions:
            for sign in (1, -1):
                y = list(x)
                y[mu] = (y[mu]+sign) % n
                y = tuple(y)
                iy = 12*site_number[y]
                color = link(x, mu) if sign == 1 else link(y, mu)
                if sign == -1:
                    color = [list(row) for row in zip(*color)]
                seam = -1 if (antiperiodic and mu == 0 and
                               ((sign == 1 and x[0] == n-1) or
                                (sign == -1 and x[0] == 0))) else 1
                for a in range(4):
                    for b in range(4):
                        spin = add(ONE if a == b else ZERO,
                                   scale(GAMMA[mu][a][b], -sign))
                        if spin == ZERO:
                            continue
                        for c in range(3):
                            for d in range(3):
                                if color[c][d]:
                                    insert(ix+3*a+c, iy+3*b+d,
                                           scale(spin, -F(seam, 2)*color[c][d]))
    return entries, 12*n**4


def norm_squared(entries):
    return sum(a*a+b*b for a, b in entries.values())


def kernel_witness(entries, dimension):
    # A vector in the complete original space; the full matrix is unchanged.
    vector = [F(1) if i % 3 != 2 else F(0) for i in range(dimension)]
    answer = [ZERO for _ in vector]
    for (i, j), value in entries.items():
        answer[i] = add(answer[i], scale(value, vector[j]))
    return all(v == ZERO for v in answer)


def exact_exp_partial(x, degree):
    return sum((x**j)/factorial(j) for j in range(degree+1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, default=ROOT/'source_cache',
                        help='Directory containing the eight exact pinned source files.')
    args = parser.parse_args()
    manifest = json.loads((ROOT/'spatial_tilt_sources.json').read_text())
    source_checks = []
    for source in manifest['sources']:
        source_path = args.source_root/Path(source['file']).name
        if not source_path.is_file():
            raise SystemExit('Missing pinned source: '+str(source_path)+
                             '; fetch '+source['source_url'])
        content = source_path.read_bytes()
        digest = hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()
        assert digest == source['git_blob_sha'], source['file']
        source_checks.append({'file': source['file'], 'git_blob_sha': digest})

    matrix_checks = []
    for n, mass, background in [(3, F(-1, 2592), 'noncommuting'),
                                 (4, F(1, 2592), 'noncommuting'),
                                 (3, F(0), 'singular_ap')]:
        entries, dimension = build_wilson(n, mass, background)
        expected = dimension*((mass+4)**2+4)
        actual = norm_squared(entries)
        assert actual == expected
        if background == 'singular_ap':
            assert kernel_witness(entries, dimension)
        matrix_checks.append({'period': n, 'mass': str(mass),
                              'dimension': dimension, 'background': background,
                              'nonzero_matrix_entries': len(entries),
                              'trace_Ddagger_D': str(actual),
                              'kernel_witness_retained': background == 'singular_ap'})

    # Negative controls target a dropped full direction and the physical AP seam.
    shortened, dimension = build_wilson(3, F(0), 'noncommuting', directions=range(3))
    assert norm_squared(shortened) != dimension*20
    periodic, dimension = build_wilson(3, F(0), 'singular_ap', antiperiodic=False)
    assert not kernel_witness(periodic, dimension)

    cap = F(-1, 2592)
    ratio = ((cap+4)**2+4)/(cap+1)**2
    assert ratio == F(134348545, 6713281)
    assert exact_exp_partial(F(3), 16) > ratio
    assert exact_exp_partial(F(7, 10), 4) > 2
    assert 6*F(3, 2) == 9  # two halvings in each of three planes
    assert F(4, 3)*(9+9*F(7, 10)) == F(102, 5)
    assert F(102, 5)/48 == F(17, 40)
    assert 16*F(102, 5) == F(1632, 5)
    assert F(1632, 5)*F(1, 2)*F(31, 60) == F(2108, 25)
    assert F(2108, 25)/F(31, 5) == F(68, 5)
    assert F(2108, 25)*3*F(2592, 2591)/4 == F(4097952, 64775)
    assert F(1632, 5)*F(1, 2)*F(13, 25) == F(10608, 125)
    assert F(10608, 5) < 2184
    # e < sum_{j=0}^4 1/j! + (1/5!)/(1-1/6) < 11/4.
    assert exact_exp_partial(F(1), 4)+F(1, factorial(5))*F(6, 5) < F(11, 4)
    assert 11**7 < 36**2*4**7
    assert F(68, 5) < 14

    receipt = {
        'proof_sha256': hashlib.sha256((ROOT/'simultaneous_spatial_tilt.md').read_bytes()).hexdigest(),
        'status': 'passed',
        'scope': 'Exact source hashes, full original Wilson matrix algebra, and rational constants; no Haar integration, continuum construction, Lean build, or score assessment.',
        'source_checks': source_checks,
        'full_operator_checks': matrix_checks,
        'negative_controls_rejected': ['one omitted full Wilson direction', 'wrong temporal seam in the retained-kernel fixture'],
        'arithmetic': {'mass_cap_ratio': str(ratio), 'spatial_pressure_constant': '102/5',
                       'prior_pressure_constant': '48', 'constant_ratio': '17/40',
                       'magnetic_derivative_coefficient': '2108/25',
                       'whole_cap_coefficient_at_beta_4logN': '4097952/64775'},
    }
    (ROOT/'verification_receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'exact_git_blobs': len(source_checks),
                      'full_operator_dimensions': [q['dimension'] for q in matrix_checks],
                      'negative_controls_rejected': 2, 'receipt': 'verification_receipt.json'}))


if __name__ == '__main__':
    main()
