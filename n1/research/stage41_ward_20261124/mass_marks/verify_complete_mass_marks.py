#!/usr/bin/env python3
"""Exact full twelve-generator checks for the mass-mark polynomial bound.

These are finite skew-matrix controls, not a physical Wilson ensemble.
The general complex-matrix theorem is proved in the companion note.
"""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import factorial
from pathlib import Path
import json


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q):
    out = [Fraction(0)] * max(len(p), len(q))
    for i, x in enumerate(p):
        out[i] += x
    for i, x in enumerate(q):
        out[i] += x
    return trim(out)


def mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return trim(out)


def scale(p, a):
    return trim([a * x for x in p])


def derivative(p):
    return trim([i * p[i] for i in range(1, len(p))] or [Fraction(0)])


def value(p, x):
    out = Fraction(0)
    for a in reversed(p):
        out = out * x + a
    return out


def transpose(a):
    return [list(row) for row in zip(*a)]


def product(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Fraction(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def identity(n):
    return [[Fraction(i == j) for j in range(n)] for i in range(n)]


def paired(entries):
    a = [[Fraction(0) for _ in range(12)] for _ in range(12)]
    for j, x in enumerate(entries):
        a[2*j][2*j+1] = x
        a[2*j+1][2*j] = -x
    return a


def determinant(a):
    """Independent exact Gaussian elimination at a scalar mass."""
    a = [row[:] for row in a]
    out = Fraction(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            out = -out
        p = a[j][j]
        out *= p
        for i in range(j+1, len(a)):
            f = a[i][j] / p
            for k in range(j+1, len(a)):
                a[i][k] -= f * a[j][k]
            a[i][j] = 0
    return out


def run():
    unit = paired([Fraction(1)] * 6)
    rotation = identity(12)
    for i, j in [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (0, 11)]:
        rotation[i][i] = rotation[j][j] = Fraction(3, 5)
        rotation[i][j] = Fraction(4, 5)
        rotation[j][i] = Fraction(-4, 5)
    assert product(transpose(rotation), rotation) == identity(12)
    direction = product(product(transpose(rotation), unit), rotation)
    assert product(transpose(direction), direction) == identity(12)

    families = [
        ('complete noncommuting full rank', [Fraction(j+1, 7) for j in range(6)], direction),
        ('complete noncommuting kernel pair', [Fraction(j, 7) for j in range(6)], direction),
        ('sharp aligned bound', [Fraction(2)] * 6, unit),
        ('full kernel and saturation', [Fraction(0)] * 6, direction),
    ]
    masses = [Fraction(-3, 4), Fraction(0), Fraction(1, 4), Fraction(2)]
    counters = {'complete_source_labels': 0, 'odd_coefficients': 0,
                'derivative_bounds': 0, 'degree_vanishing': 0,
                'sharp_equalities': 0, 'determinant_identities': 0,
                'zero_partition_saturation_controls': 0}
    coefficient_digest = sha256()
    summaries = []
    full = (1 << 12) - 1
    for title, singular, mass_direction in families:
        constant = paired(singular)
        if 'noncommuting' in title:
            assert product(constant, mass_direction) != product(mass_direction, constant)
        entries = [[(constant[i][j], mass_direction[i][j]) for j in range(12)]
                   for i in range(12)]

        @lru_cache(None)
        def pfaff(mask):
            if mask == 0:
                return (Fraction(1),)
            labels = [i for i in range(12) if mask & (1 << i)]
            if len(labels) % 2:
                return (Fraction(0),)
            first = labels[0]
            out = (Fraction(0),)
            for place, other in enumerate(labels[1:]):
                term = mul(entries[first][other],
                           pfaff(mask ^ (1 << first) ^ (1 << other)))
                out = add(out, scale(term, 1 if place % 2 == 0 else -1))
            return out

        for source in range(1 << 12):
            counters['complete_source_labels'] += 1
            polynomial = pfaff(full ^ source)
            coefficient_digest.update((title + ':' + str(source) + ':' +
                                       ','.join(map(str, polynomial)) + '\n').encode())
            if source.bit_count() % 2:
                assert polynomial == (0,)
                counters['odd_coefficients'] += 1
                continue
            degree = 6 - source.bit_count() // 2
            assert len(polynomial) <= degree + 1
            marked = polynomial
            for order in range(degree + 1):
                for mass in masses:
                    bound = Fraction(factorial(degree), factorial(degree-order))
                    bound *= (max(singular) + abs(mass)) ** (degree-order)
                    actual = abs(value(marked, mass))
                    assert actual <= bound, (title, source, order, mass, actual, bound)
                    counters['derivative_bounds'] += 1
                    if title == 'sharp aligned bound' and mass >= 0:
                        # Equality when the complement consists of complete canonical pairs.
                        complement = full ^ source
                        complete_pairs = all(bool(complement & (1 << (2*j))) ==
                                             bool(complement & (1 << (2*j+1))) for j in range(6))
                        if complete_pairs:
                            assert actual == bound
                            counters['sharp_equalities'] += 1
                marked = derivative(marked)
            assert marked == (0,)
            counters['degree_vanishing'] += 1

        # Both sides have degree at most twelve. Thirteen exact evaluations
        # establish the full polynomial identity independently of Pfaffian recursion.
        for j in range(13):
            mass = Fraction(j-6, 5)
            a = [[constant[i][k] + mass * mass_direction[i][k]
                  for k in range(12)] for i in range(12)]
            assert value(pfaff(full), mass) ** 2 == determinant(a)
            counters['determinant_identities'] += 1
        if 0 in singular:
            assert value(pfaff(full), Fraction(0)) == 0
            assert pfaff(0) == (1,)
            counters['zero_partition_saturation_controls'] += 1
        summaries.append({'family': title, 'all_original_generators': 12,
                          'all_source_subsets': 4096,
                          'constant_norm': str(max(singular)),
                          'mass_direction_norm': '1'})

    path = Path(__file__)
    result = {'status': 'passed', 'input_commit': '510b290145227725715cff8cd36b0842652beb48',
              'task': 'stage41-ward-20261124', 'issue': 104,
              'arithmetic': 'fractions.Fraction; no floating point',
              'scope': 'Complete finite skew-matrix algebra. Not a Wilson ensemble or trajectory certificate.',
              'proof_sha256': sha256(path.with_name('complete_mass_mark_bounds.md').read_bytes()).hexdigest(),
              'script_sha256': sha256(path.read_bytes()).hexdigest(),
              'complete_polynomial_digest': coefficient_digest.hexdigest(),
              'families': summaries, 'counters': counters}
    path.with_name('complete_mass_marks_certificate.json').write_text(
        json.dumps(result, indent=2, sort_keys=True) + '\n')
    return result


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
