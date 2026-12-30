#!/usr/bin/env python3
"""Exact independent reflection-matrix cross-check.
Usage: python physical-matrix-crosscheck.py /path/to/assembled-owner-project /path/to/packet
Specifically supply two arguments: owner_project_dir and packet_dir.
Requires SymPy; all matrix entries and operations are Gaussian rationals.
"""
import argparse
import itertools
import re
from pathlib import Path
import sympy as S

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('owner_project_dir', type=Path)
parser.add_argument('packet_dir', type=Path)
args = parser.parse_args()
B = args.owner_project_dir / 'Paper'
step02 = (B / 'Step02.lean').read_text()
sy = (B / 'Symmetry.lean').read_text()
tar = (args.packet_dir / 'words' / 'TargetReflection.lean').read_text()


def matrices(s):
    return [S.Matrix([[S.sympify(x.strip(), locals={'I': S.I})
                       for x in row.split(',')] for row in m.split(';')])
            for m in re.findall(r'!!\[([^]]+)\]', s)]


G = matrices(step02.split('def gamma :', 1)[1].split('def gammaFive', 1)[0])
G5 = matrices(step02.split('def gammaFive', 1)[1].split('abbrev Component', 1)[0])[0]
C = matrices(sy.split('def chargeConj', 1)[1].split('/--', 1)[0])[0]
J = matrices(sy.split('def realForm', 1)[1].split('lemma spin_mul', 1)[0])[0]
explicit = matrices(tar.split('def targetSpinReflectionExplicit', 1)[1]
                   .split('theorem targetSpinReflection_explicit', 1)[0])
assert len(G) == len(explicit) == 4 and C.shape == J.shape == G5.shape == (4, 4)
Co = -J * G5
assert Co == -C
labels = [('B', u) for u in (False, True)] + [
    ('F', *x) for x in itertools.product(range(4), repeat=3)]
for a, g in enumerate(G):
    q = C * g
    assert q == explicit[a]
    assert (S.conjugate(S.I)/S.I) * (Co*g) == q
    assert q.conjugate() * q == S.eye(4)
    for u in (False, True):
        b = C * (S.eye(4) + (1 if u else -1) * G5) / 2
        bb = C * (S.eye(4) + (-1 if u else 1) * G5) / 2
        assert -q.T * b.conjugate() * q == bb

    def coeff(x, y):
        if x[0] != y[0]:
            return S.Integer(0)
        if x[0] == 'B':
            return S.Integer(x[1] != y[1])
        _, r, s, b = x
        _, rp, sp, bp = y
        return ((-1 if a == r else 1) * (-1 if a == s else 1) * q[b, bp]
                if (r, s) == (rp, sp) else S.Integer(0))

    R = S.SparseMatrix(66, 66, lambda i, j: coeff(labels[i], labels[j]))
    assert R.conjugate() * R == S.eye(66)
    assert all(coeff(x, y) == 0 for x in labels for y in labels if x[0] != y[0])
    print('axis', a, ': source phase adapter, literal spin entries, both bilinears, '
          'all 66-label anti-linear involution and grade blocks PASS')
print('All checks exact symbolic Gaussian-rational arithmetic; no floating-point tolerances.')
