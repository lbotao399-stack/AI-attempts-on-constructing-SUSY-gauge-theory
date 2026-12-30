#!/usr/bin/env python3
"""Exact finite checks for the native Neumann low-mode supplier.

The all-field rank bound is analytic, not inferred from these fixtures.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import itertools
import json
from math import factorial
from pathlib import Path


def zeros(n, m=None):
    return [[F(0) for _ in range(n if m is None else m)] for _ in range(n)]


def identity(n):
    A = zeros(n)
    for i in range(n):
        A[i][i] = F(1)
    return A


def transpose(A):
    return list(map(list, zip(*A)))


def add(A, B):
    return [[a + b for a, b in zip(x, y)] for x, y in zip(A, B)]


def scale(A, c):
    return [[c * a for a in row] for row in A]


def multiply(A, B):
    Bt = transpose(B)
    return [[sum((a * b for a, b in zip(row, col)), F()) for col in Bt] for row in A]


def inverse(A):
    n = len(A)
    out = [row[:] + e for row, e in zip(A, identity(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if out[i][j])
        out[j], out[pivot] = out[pivot], out[j]
        c = out[j][j]
        out[j] = [x / c for x in out[j]]
        for i in range(n):
            if i != j:
                c = out[i][j]
                out[i] = [x - c * y for x, y in zip(out[i], out[j])]
    return [row[n:] for row in out]


def pfaffian(A):
    n = len(A)
    assert n % 2 == 0
    assert all(A[i][j] == -A[j][i] for i in range(n) for j in range(n))
    @lru_cache(None)
    def rec(indices):
        if not indices:
            return F(1)
        i = indices[0]
        answer = F()
        for position in range(1, len(indices)):
            j = indices[position]
            if A[i][j]:
                answer += (-1) ** (position + 1) * A[i][j] * rec(indices[1:position] + indices[position + 1:])
        return answer
    return rec(tuple(range(n)))


def bordered(A, R, contact=None):
    n, r = len(A), len(R)
    out = zeros(n + r)
    for i in range(n):
        for j in range(n):
            out[i][j] = A[i][j]
    for a in range(r):
        for i in range(n):
            out[i][n + a] = R[a][i]
            out[n + a][i] = -R[a][i]
    if contact is not None:
        for a in range(r):
            for c in range(r):
                out[n + a][n + c] = contact[a][c]
    return out


def charge(n):
    A = zeros(n)
    for i in range(0, n, 2):
        A[i][i + 1] = F(1)
        A[i + 1][i] = F(-1)
    return A


def uniformization_walks():
    counts = Counter()
    R = [[F(3, 5), F(-4, 5), F(0)], [F(4, 5), F(3, 5), F(0)], [F(0), F(0), F(1)]]
    S = [[F(1), F(0), F(0)], [F(0), F(5, 13), F(-12, 13)], [F(0), F(12, 13), F(5, 13)]]
    assert multiply(R, transpose(R)) == identity(3)
    assert multiply(S, transpose(S)) == identity(3)
    assert multiply(R, S) != multiply(S, R)
    counts['orthogonal_noncommuting_fixtures'] += 3
    for dim, b in ((1, 3), (2, 3)):
        sites = list(itertools.product(range(b), repeat=dim))
        index = {x: i for i, x in enumerate(sites)}
        n = len(sites)
        K0 = zeros(n)
        K = zeros(3 * n)
        for x, i in index.items():
            degree = sum((x[a] > 0) + (x[a] < b - 1) for a in range(dim))
            K0[i][i] = F(8 - degree)
            for color in range(3):
                K[3 * i + color][3 * i + color] = F(8 - degree)
            for axis in range(dim):
                if x[axis] == b - 1:
                    continue
                y = list(x)
                y[axis] += 1
                j = index[tuple(y)]
                T = R if (sum(x) + axis) % 2 else S
                K0[i][j] = K0[j][i] = F(1)
                for a in range(3):
                    for c in range(3):
                        K[3 * i + a][3 * j + c] = T[a][c]
                        K[3 * j + c][3 * i + a] = T[a][c]
        assert all(sum(row) == 8 for row in K0)
        scalar = identity(n)
        matrix = identity(3 * n)
        for power in range(7):
            for i in range(n):
                trace = sum(matrix[3 * i + a][3 * i + a] for a in range(3))
                assert trace <= 3 * scalar[i][i]
                counts['walk_diagonal_trace_bounds'] += 1
                for j in range(n):
                    frobenius_square = sum(matrix[3 * i + a][3 * j + c] ** 2
                                           for a in range(3) for c in range(3))
                    assert frobenius_square <= 3 * scalar[i][j] ** 2
                    counts['walk_block_frobenius_bounds'] += 1
            if power != 6:
                matrix = multiply(K, matrix)
                scalar = multiply(K0, scalar)
    return counts


def source_borders():
    counts = Counter()
    high = scale(charge(4), F(2))
    high_inv = inverse(high)
    for nlow in (0, 4, 8):
        if nlow == 0:
            for nr in (0, 2, 4):
                rows = identity(4)[:nr]
                rhs = F(1) if nr == 0 else pfaffian(multiply(multiply(rows, high_inv), transpose(rows)))
                assert pfaffian(bordered(high, rows)) == pfaffian(high) * rhs
                counts['empty_low_complete_borders'] += 1
            continue
        mixing = [[F(((i + 2) * (j + 3)) % 7 - 3, 5) for j in range(nlow)] for i in range(4)]
        correction = multiply(multiply(transpose(mixing), high_inv), mixing)
        for kind in ('regular', 'singular', 'negative'):
            schur = charge(nlow)
            if kind == 'singular':
                schur[0][1] = schur[1][0] = F(0)
            if kind == 'negative':
                schur[0][1] = F(-1)
                schur[1][0] = F(1)
            low = add(schur, scale(correction, F(-1)))
            A = [high[i] + mixing[i] for i in range(4)]
            A += [[-mixing[j][i] for j in range(4)] + low[i] for i in range(nlow)]
            for nr in (0, 2, 4, 6):
                rows = [[F(((i + 1) * (k + 2)) % 11 - 5, 7) for k in range(4 + nlow)] for i in range(nr)]
                if nr == 0:
                    effective, contact = [], []
                else:
                    Rh = [row[:4] for row in rows]
                    Rl = [row[4:] for row in rows]
                    effective = add(Rl, scale(multiply(multiply(Rh, high_inv), mixing), F(-1)))
                    contact = multiply(multiply(Rh, high_inv), transpose(Rh))
                full = pfaffian(bordered(A, rows))
                reduced = pfaffian(high) * pfaffian(bordered(schur, effective, contact))
                assert full == reduced
                counts['complete_oriented_source_borders'] += 1

    # A genuinely saturated singular low block needs the full high contact.
    A = zeros(8)
    for i in range(4):
        for j in range(4):
            A[i][j] = high[i][j]
    rows = [identity(8)[i] for i in (0, 1, 4, 5, 6, 7)]
    Rh, Rl = [r[:4] for r in rows], [r[4:] for r in rows]
    contact = multiply(multiply(Rh, high_inv), transpose(Rh))
    full = pfaffian(bordered(A, rows))
    good = pfaffian(high) * pfaffian(bordered(zeros(4), Rl, contact))
    bad = pfaffian(high) * pfaffian(bordered(zeros(4), Rl, zeros(6)))
    assert full == good and full != 0 and bad == 0
    counts['singular_saturation_contact_negative_controls'] += 1

    # Repeat a determinant-minus-one color change on all four original spins.
    O = identity(8)
    for i in range(4):
        O[i][i] = F(-1)
    C = charge(8)
    assert multiply(multiply(transpose(O), C), O) == C
    assert pfaffian(multiply(multiply(transpose(O), A), O)) == pfaffian(A)
    assert pfaffian(bordered(multiply(multiply(transpose(O), A), O), multiply(rows, O))) == full
    counts['full_spin_orientation_checks'] += 3
    return counts


def run(source_root):
    counts = Counter()
    assert sum((F(4 ** n, factorial(n)) for n in range(8)), F()) == F(16319, 315) > 50
    assert F(7, 2) - 3 * F(50, 49) ** 4 == F(2853607, 11529602) > 0
    assert 4 * (1 - F(1, 8)) == F(7, 2)
    assert 3 * 4 == 12
    counts['heat_count_rational_constants'] += 4
    # Scalar 3-site Neumann eigenvalues and endpoint degree-one rows.
    H0 = [[F(1), F(-1), F(0)], [F(-1), F(2), F(-1)], [F(0), F(-1), F(1)]]
    for eig, vec in ((0, [1, 1, 1]), (1, [1, 0, -1]), (3, [1, -2, 1])):
        v = [[F(x)] for x in vec]
        assert multiply(H0, v) == scale(v, F(eig))
        counts['neumann_endpoint_eigenvectors'] += 1
    for b in (3, 9, 27, 81):
        a, gamma = F(1, 16 * b * b), F(2, b - 1)
        assert -F(1, 32 * b * b) + a == F(1, 32 * b * b)
        counts['high_compression_constants'] += 1
        for sigma in (F(1), F(1, 2), F(3, 5), F(1, 9)):
            c = a * gamma * sigma * sigma / (a + gamma * (1 + sigma * sigma))
            assert c == sigma * sigma / (16 * b * b * (1 + sigma * sigma) + F(b - 1, 2))
            assert c >= sigma * sigma / (33 * b * b)
            counts['overlap_constant_identities'] += 2
            for u in (F(0), F(1, 3), F(1), F(2), F(7)):
                for v in (F(0), F(1, 9), F(1), F(2), F(8)):
                    q = max(sigma * u - v, F(0))
                    assert gamma * q * q + a * v * v >= c * (u * u + v * v)
                    counts['overlap_reverse_triangle_cases'] += 1
        if b >= 9:
            t = F(320, b ** 3)
            assert 0 < t < 1
            assert t / (1 - t) == F(320, b ** 3 - 320)
            counts['witness_lowmode_overlap_bounds'] += 2
    counts.update(uniformization_walks())
    counts.update(source_borders())
    if source_root is not None:
        manifest = json.loads((Path(__file__).parent / 'cell_low_modes_sources.json').read_text())
        for record in manifest['sources']:
            raw = (source_root / record['path']).read_bytes()
            value = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
            assert value == record['git_blob_sha'], (record['path'], value)
            counts['immutable_source_blobs'] += 1
    return {
        'status': 'passed',
        'arithmetic': 'exact rational matrices and polynomials',
        'checks_by_suite': dict(sorted(counts.items())),
        'counted_exact_assertions': sum(counts.values()),
        'scope': 'Finite uniformization-walk, constant, overlap and complete oriented source-border replay; no physical Haar integration, arbitrary-depth induction or Lean proof.',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-root', type=Path)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    result = run(args.source_root)
    print(json.dumps(result, indent=2, sort_keys=True) if args.json else result)
