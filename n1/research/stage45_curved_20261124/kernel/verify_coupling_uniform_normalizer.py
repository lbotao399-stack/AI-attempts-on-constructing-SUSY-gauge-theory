#!/usr/bin/env python3
"""Exact finite algebra supporting the separately stated analytic theorem."""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import sympy as sp


def multiply(a, b, degree):
    out = [F(0) for _ in range(degree + 1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= degree:
                out[i + j] += x * y
    return out


def reciprocal(a, degree):
    assert a[0] == 1
    out = [F(1)] + [F(0) for _ in range(degree)]
    for n in range(1, degree + 1):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, n + 1))
    return out


def check_series(degree=16):
    # Here s=h**2. Compare Haar moments with the entire Bessel series.
    moments = [F(math.comb(2 * n, n), (n + 1) * 4**n)
               for n in range(degree + 2)]
    for n in range(degree + 1):
        assert (2 * n + 4) * moments[n + 1] == (2 * n + 1) * moments[n]
    haar = [moments[n] / math.factorial(2 * n) for n in range(degree + 2)]
    bessel = [F(1, 4**n * math.factorial(n) * math.factorial(n + 1))
              for n in range(degree + 2)]
    assert haar == bessel
    derivative = [(n + 1) * bessel[n + 1] for n in range(degree + 1)]
    log_derivative = multiply(derivative, reciprocal(bessel, degree), degree)
    # s Z''+2 Z'-Z/4=0 gives s(P'+P**2)+2P-1/4=0.
    square = multiply(log_derivative, log_derivative, degree)
    assert log_derivative[0] == F(1, 8)
    for n in range(1, degree + 1):
        assert (n + 2) * log_derivative[n] + square[n - 1] == 0
    rayleigh = [F(1, 8)]
    for n in range(1, degree + 1):
        rayleigh.append(sum(rayleigh[k] * rayleigh[n - 1 - k]
                            for k in range(n)) / (n + 2))
    assert all(x > 0 for x in rayleigh)
    assert log_derivative == [(-1)**n * rayleigh[n] for n in range(degree + 1)]
    logarithm = [F(0)] + [log_derivative[n - 1] / n
                          for n in range(1, degree + 1)]
    assert logarithm[1:4] == [F(1, 8), -F(1, 384), F(1, 9216)]
    g, s = sp.symbols('g s', positive=True)
    y1, y2 = sp.symbols('y1 y2')
    assert sp.expand(g**4 * (s * (y2 / g**2 + y1**2 / g**4)
                                 + 2 * y1 / g**2 - 4 / g**4)
                     - (g**2 * s * y2 + s * y1**2 + 2 * g**2 * y1 - 4)) == 0
    return {'degree': degree, 'haar_coefficients_checked': len(haar),
            'rayleigh_sums': [str(x) for x in rayleigh],
            'log_coefficients': [str(x) for x in logarithm]}


def root_path(offset, direction):
    position = [0, 0, 0, 0]
    edges = []
    for mu in range(4):
        for _ in range(offset[mu]):
            edges.append((tuple(position), mu, 1))
            position[mu] += 1
    for _ in range(3):
        edges.append((tuple(position), direction, 1))
        position[direction] += 1
    for mu in reversed(range(4)):
        for _ in range(offset[mu]):
            position[mu] -= 1
            edges.append((tuple(position), mu, -1))
    end = [0, 0, 0, 0]
    end[direction] = 3
    assert position == end
    return edges


def check_paths():
    lengths = Counter()
    total = 0
    for direction in range(4):
        offsets = list(itertools.product(range(3), repeat=4))
        assert len(offsets) == 81
        for offset in offsets:
            edges = root_path(offset, direction)
            assert len(edges) == 3 + 2 * sum(offset)
            position = [0, 0, 0, 0]
            for start, mu, sign in edges:
                if sign == 1:
                    assert tuple(position) == start
                    position[mu] += 1
                else:
                    position[mu] -= 1
                    assert tuple(position) == start
            assert position[direction] == 3
            assert sum(abs(x) for x in position) == 3
            lengths[len(edges)] += 1
            total += len(edges)
    assert sum(lengths.values()) == 324
    assert max(lengths) == 19
    assert max(lengths) + 1 == 20
    assert total == 3564
    return {'oriented_paths': sum(lengths.values()),
            'all_ordered_fine_occurrences': total,
            'all_numerator_occurrences': total + 324,
            'length_histogram': dict(sorted(lengths.items()))}


def check_matrix_and_constants():
    a = sp.Matrix(2, 2, sp.symbols('a0:4'))
    b = sp.Matrix(2, 2, sp.symbols('b0:4'))
    assert sp.expand((a + b).det() - a.det() - b.det()
                     - sp.trace(a.adjugate() * b)) == 0
    assert sp.expand(sp.trace(a.adjugate() * b)
                     - sp.trace(b.adjugate() * a)) == 0
    z = sp.symbols('z')
    assert sp.expand((z * a + b).det() - z**2 * a.det()
                     - z * sp.trace(a.adjugate() * b) - b.det()) == 0
    radius = F(1, 180)
    assert F(19) * radius / (1 - 19 * radius) == F(19, 161) < F(1, 8)
    assert F(20) * radius / (1 - 20 * radius) == F(1, 8)
    assert F(3, 2) * F(1, 270) == radius
    t = sp.symbols('t', real=True)
    margin = t**2 - t / 4 - sp.Rational(1, 64)
    assert margin.subs(t, sp.Rational(1, 2)) == sp.Rational(7, 64)
    assert sp.expand((2 * t - sp.Rational(1, 4))**2 - 4 * margin) == sp.Rational(1, 8)
    bound = sp.Rational(1, 2) + 4 * (t - sp.sqrt(margin))
    assert sp.simplify(bound.subs(t, sp.Rational(1, 2)) - (5 - sp.sqrt(7)) / 2) == 0
    assert 7 > 4
    assert 1 - F(2, 4) - F(1, 16) == F(7, 16)
    return {'determinant_identities': 3, 'per_coordinate_radius': '1/270',
            'per_link_half_sum_radius': '1/180', 'determinant_real_margin': '7/64',
            'potential_full_coefficient_bound': '(5-sqrt(7))/2 < 3/2'}


def main():
    here = Path(__file__).resolve().parent
    result = {
        'task': 'stage45-curved-20261124', 'issue': 99,
        'input_commit': '22fc7463f74da9aeb68d1882bbc27232365b4a8d',
        'scope': 'Exact finite algebra only; analytic uniformity is proved in the note.',
        'series': check_series(), 'paths': check_paths(),
        'matrix_and_constants': check_matrix_and_constants(),
        'proof_sha256': hashlib.sha256((here / 'coupling_uniform_normalizer.md').read_bytes()).hexdigest(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'status': 'passed',
    }
    target = here / 'coupling_uniform_normalizer_certificate.json'
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': result['status'], 'degree': result['series']['degree'],
                      'paths': result['paths']['oriented_paths'],
                      'certificate': str(target.relative_to(here.parent))}, sort_keys=True))


if __name__ == '__main__':
    main()
