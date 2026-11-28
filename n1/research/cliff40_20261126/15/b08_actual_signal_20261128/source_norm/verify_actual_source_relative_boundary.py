#!/usr/bin/env python3
"""Exact finite checks; no original Wilson compact integral is evaluated."""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha1, sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
COUNT = 0


def check(statement):
    global COUNT
    COUNT += 1
    assert statement


def clean(matrix):
    return {ij: F(value) for ij, value in matrix.items() if value}


def plus(*matrices):
    out = defaultdict(F)
    for matrix in matrices:
        for ij, value in matrix.items():
            out[ij] += value
    return clean(out)


def scale(matrix, scalar):
    return clean({ij: scalar * value for ij, value in matrix.items()})


def adjoint(matrix):
    return {(j, i): value for (i, j), value in matrix.items()}


def multiply(left, right):
    rows = defaultdict(list)
    for (j, k), value in right.items():
        rows[j].append((k, value))
    out = defaultdict(F)
    for (i, j), value in left.items():
        for k, other in rows[j]:
            out[i, k] += value * other
    return clean(out)


def word(*matrices):
    out = matrices[0]
    for matrix in matrices[1:]:
        out = multiply(out, matrix)
    return out


def trace(matrix):
    return sum((v for (i, j), v in matrix.items() if i == j), F(0))


def identity(size):
    return {(i, i): F(1) for i in range(size)}


def tensor(left, right, right_size):
    return {(i * right_size + k, j * right_size + ell): a * b
            for (i, j), a in left.items()
            for (k, ell), b in right.items()}


def diagonal_power(two_values, power, multiplicity=1):
    return {(block * multiplicity + i, block * multiplicity + i): v ** power
            for block, v in enumerate(two_values)
            for i in range(multiplicity)}


def integer_power(matrix, k):
    out = identity(2)
    for _ in range(k):
        out = multiply(out, matrix)
    return out


def ordered_power_response(matrix, derivative, k):
    powers = [integer_power(matrix, j) for j in range(k)]
    return plus(*(word(powers[j], derivative, powers[k - 1 - j])
                  for j in range(k)))


def annihilator(mode):
    out = {}
    for state in range(64):
        if state & (1 << mode):
            sign = -1 if (state & ((1 << mode) - 1)).bit_count() % 2 else 1
            out[state ^ (1 << mode), state] = F(sign)
    return out


def fock_sources():
    modes = [annihilator(mode) for mode in range(6)]
    for left in range(6):
        for right in range(6):
            check(plus(multiply(modes[left], modes[right]),
                       multiply(modes[right], modes[left])) == {})
            check(plus(multiply(modes[left], adjoint(modes[right])),
                       multiply(adjoint(modes[right]), modes[left]))
                  == (identity(64) if left == right else {}))
    first = plus(*(modes[2 * j] for j in range(3)))
    second = plus(*(modes[2 * j + 1] for j in range(3)))
    sources = [first, second, adjoint(second), scale(adjoint(first), -1)]
    parity = {(i, i): F((-1) ** i.bit_count()) for i in range(64)}
    charge = {(0, 1): F(1), (1, 0): F(-1),
              (2, 3): F(-1), (3, 2): F(1)}
    gamma0 = {(0, 2): F(1), (1, 3): F(1),
              (2, 0): F(1), (3, 1): F(1)}
    reflected = scale(multiply(charge, gamma0), -1)
    check(multiply(gamma0, gamma0) == identity(4))
    check(multiply(reflected, reflected) == identity(4))
    for a in range(4):
        check(bool(sources[a]))
        check(plus(multiply(parity, sources[a]), multiply(sources[a], parity)) == {})
        check(adjoint(sources[a]) == plus(*(
            scale(sources[b], reflected.get((a, b), 0)) for b in range(4))))
    total = sum((trace(multiply(adjoint(s), s)) for s in sources), F(0))
    check(total == 384)
    return sources, {'name': 'complete_128_state_sources', 'passed': True,
                     'fock_dimension': 64, 'complete_dimension': 128,
                     'complex_modes': 6, 'spinor_outputs': 4,
                     'complete_fermionic_source_square_trace': str(total)}


def response_power(r, k):
    off = r * (1 - r ** (2 * k)) / (2 * (1 - r * r))
    return {(0, 0): F(k, 2), (0, 1): off, (1, 0): off,
            (1, 1): F(k, 2) * r ** (2 * k)}


def complete_response(sources):
    cases = []
    for N, r in [(36, F(1, 2)), (39, F(1, 3))]:
        t = N // 3
        values = [F(1), r * r]
        A = {(0, 0): -(r ** t), (0, 1): F(1), (1, 0): F(1)}
        full_sources = [tensor(A, s, 64) for s in sources]
        long = diagonal_power(values, 2 * t, 64)
        short = diagonal_power(values, t, 64)
        dlong = tensor(response_power(r, 2 * t), identity(64), 64)
        dshort = tensor(response_power(r, t), identity(64), 64)
        raw = sum((trace(word(long, adjoint(s), short, s))
                   for s in full_sources), F(0))
        draw = sum((trace(word(dlong, adjoint(s), short, s))
                    + trace(word(long, adjoint(s), dshort, s))
                    for s in full_sources), F(0))
        Z = trace(diagonal_power(values, N, 64))
        dZ = trace(tensor(response_power(r, N), identity(64), 64))
        raw_expected = 384 * (2 * r ** (2 * t) + r ** (4 * t))
        draw_expected = 384 * (
            F(N, 2) * (2 * r ** (2 * t) + r ** (4 * t))
            - r ** (t + 1) * (2 - r ** (2 * t) - r ** (4 * t)) / (1 - r * r))
        response = draw / raw - dZ / Z
        expected = -r ** (1 - t) * (1 - r ** (2 * t)) / (1 - r * r)
        check(raw == raw_expected)
        check(draw == draw_expected)
        check(Z == 64 * (1 + r ** (2 * N)))
        check(dZ / Z == F(N, 2))
        check(response == expected)
        check(response < -r ** (1 - t))
        check(raw / (N ** 3 * Z)
              == F(6, N ** 3) * (2 * r ** (2 * t) + r ** (4 * t))
              / (1 + r ** (2 * N)))
        # Every ordered derivative placement, independently of the closed sum.
        D = {(0, 0): F(1, 2), (0, 1): r / 2,
             (1, 0): r / 2, (1, 1): r * r / 2}
        for k in {t, 2 * t, N}:
            ordered = plus(*(word(diagonal_power(values, j), D,
                                  diagonal_power(values, k - 1 - j))
                             for j in range(k)))
            check(ordered == response_power(r, k))
        inverse_half = {(0, 0): F(1), (1, 1): 1 / r}
        relative = word(inverse_half, D, inverse_half)
        check(relative == {(i, j): F(1, 2) for i in range(2) for j in range(2)})
        check(multiply(relative, relative) == relative)
        cases.append({'N': N, 't': t, 'r': str(r),
                      'complete_raw_trace': str(raw),
                      'complete_partition': str(Z),
                      'complete_partition_log_response': str(dZ / Z),
                      'normalized_log_response': str(response),
                      'both_image_terms': [str(r ** (2 * t)), str(r ** (4 * t))]})
    # A fixed source, independent of N and both transfer parameters.
    N, t, r = 36, 12, F(1, 64)
    u = r ** (t - 1)
    D = {(0, 0): F(1, 2), (0, 1): r / 2,
         (1, 0): r / 2, (1, 1): r * r / 2}
    T = plus(diagonal_power([F(1), r * r], 1), scale(D, u))
    fixed_A = {(0, 1): F(1), (1, 0): F(1)}
    full_sources = [tensor(fixed_A, s, 64) for s in sources]
    long = tensor(integer_power(T, 2 * t), identity(64), 64)
    short = tensor(integer_power(T, t), identity(64), 64)
    dlong = tensor(ordered_power_response(T, D, 2 * t), identity(64), 64)
    dshort = tensor(ordered_power_response(T, D, t), identity(64), 64)
    raw = sum((trace(word(long, adjoint(s), short, s))
               for s in full_sources), F(0))
    draw = sum((trace(word(dlong, adjoint(s), short, s))
                + trace(word(long, adjoint(s), dshort, s))
                for s in full_sources), F(0))
    Z = 64 * trace(integer_power(T, N))
    dZ = 64 * trace(ordered_power_response(T, D, N))
    response = draw / raw - dZ / Z
    lower = r ** (1 - t) / (12 * 3 ** N) - N
    check(raw <= 384 * 6 * 3 ** N * r ** (2 * t))
    check(draw >= 384 * r ** (t + 1) / 2)
    check(0 <= dZ / Z <= N)
    check(response >= lower > 0)
    for k in (t, 2 * t):
        power = integer_power(T, k)
        check(power[0, 0] <= 3 ** k)
        check(power[0, 1] == power[1, 0] <= 3 ** k * r ** t)
        check(power[1, 1] <= 3 ** k * (r ** (2 * k) + r ** (2 * t)))
    fixed = {'N': N, 't': t, 'r': str(r), 'u': str(u),
             'source_matrix': [[0, 1], [1, 0]],
             'all_128_states_included': True,
             'normalized_response_lower_bound': str(lower),
             'normalized_log_response': str(response),
             'normalized_response_positive': response > 0,
             'response_fraction_numerator_digits': len(str(response.numerator)),
             'response_fraction_denominator_digits': len(str(response.denominator))}
    return {'name': 'complete_normalized_transfer_response', 'passed': True,
            'cases': cases, 'fixed_source_case': fixed}


def positive_insertion(sources):
    V = {(0, 0): F(3, 256), (0, 1): F(-1, 16),
         (1, 0): F(-1, 16), (1, 1): F(129, 256)}
    Iminus = plus(identity(2), scale(V, -1))
    determinant = lambda q: q.get((0, 0), 0) * q.get((1, 1), 0) - q.get((0, 1), 0) * q.get((1, 0), 0)
    check(determinant(V) == F(131, 65536))
    check(determinant(Iminus) == F(31875, 65536))
    check(V[0, 0] > 0 and Iminus[0, 0] > 0)
    A = {(0, 0): F(1), (0, 1): F(1), (1, 0): F(1), (1, 1): F(2)}
    full_sources = [tensor(A, s, 64) for s in sources]
    fullV = tensor(V, identity(64), 64)
    cases = []
    for N in [36, 39]:
        t = N // 3
        values = [F(1), F(1, 2)]
        q = F(1, 2) ** t
        long = diagonal_power(values, 2 * t, 64)
        short = diagonal_power(values, t, 64)
        before = diagonal_power(values, 2 * t - 1, 64)
        one = diagonal_power(values, 1, 64)
        raw = sum((trace(word(long, adjoint(s), short, s))
                   for s in full_sources), F(0))
        inserted = sum((trace(word(before, fullV, one, adjoint(s), short, s))
                        for s in full_sources), F(0))
        expected = (F(3, 256) * (1 + q)
                    + F(129, 256) * q * q * (1 + 4 * q)
                    - F(1, 16) * (1 + 2 * q) * (F(1, 2) + 2 * q * q))
        check(raw == 384 * (1 + q + q * q * (1 + 4 * q)))
        check(inserted == 384 * expected)
        check(expected < -F(1, 64))
        check(inserted / raw < 0)
        cases.append({'N': N, 't': t, 'complete_inserted_trace': str(inserted),
                      'complete_uninserted_trace': str(raw),
                      'normalized_inserted_ratio': str(inserted / raw),
                      'two_dimensional_inserted_trace': str(expected)})
    check(3 * (1 + F(1, 2) ** 12)
          + 129 * F(1, 2) ** 24 * (1 + F(1, 2) ** 10) < 4)
    return {'name': 'positive_insertion_negative_source_functional',
            'passed': True, 'cases': cases}


def original_spatial_plaquette_count():
    # Enumerate the complete spatial slice; the single varying link is
    # at the origin in direction zero among the three spatial axes.
    N = 36
    origin = (0, 0, 0)
    chosen = (origin, 0)

    def shifted(x, axis, sign=1):
        y = list(x)
        y[axis] = (y[axis] + sign) % N
        return tuple(y)

    affected = []
    all_plaquettes = 0
    for x in product(range(N), repeat=3):
        for mu in range(3):
            for nu in range(mu + 1, 3):
                all_plaquettes += 1
                edges = [(x, mu, 1), (shifted(x, mu), nu, 1),
                         (shifted(x, nu), mu, -1), (x, nu, -1)]
                power = sum(sign for base, direction, sign in edges
                            if (base, direction) == chosen)
                if power:
                    affected.append({'base': x, 'plane': (mu, nu),
                                     'holonomy_power': power})
    check(all_plaquettes == 3 * N ** 3)
    check(len(affected) == 4)
    check(sorted(p['holonomy_power'] for p in affected) == [-1, -1, 1, 1])
    # Each trace is z+z^(-1), so sum_p(1-tr(U_p)/2)
    # has Laurent coefficients 4,-2,-2, with no other affected term.
    return {'name': 'actual_complete_spatial_plaquette_laurent_factor',
            'passed': True, 'N': N, 'all_spatial_plaquettes': all_plaquettes,
            'affected_plaquettes': affected,
            'exact_spatial_weight': 'exp[2 beta (z+z^(-1)-2)]',
            'analytic_boundary': 'The infinite-support conclusion is the written essential-singularity and positive-character proof, not a finite truncation test.'}


def provenance():
    registry = json.loads((ROOT / 'source_registry.json').read_text())
    for source in registry['sources']:
        data = (ROOT / source['local_copy']).read_bytes()
        check(sha256(data).hexdigest() == source['sha256'])
        check(sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
              == source['git_blob_sha1'])
        check(len(data) == source['bytes'])
    return {'name': 'immutable_source_provenance', 'passed': True,
            'source_count': len(registry['sources']),
            'excluded_from_scientific_group_count': True,
            'input_commit': registry['input_commit'],
            'input_tree': registry['input_tree']}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    sources, source_group = fock_sources()
    groups = [source_group, complete_response(sources),
              positive_insertion(sources), original_spatial_plaquette_count()]
    science_assertions = COUNT
    pins = provenance()
    result = {'author': 'ChatGPT, GPT-6 Astra Pro, /root/actual_signal_454',
              'human_operator': 'Li Botao',
              'scientific_group_count': len(groups),
              'scientific_internal_assertions': science_assertions,
              'groups': groups, 'provenance': pins,
              'status': 'exact finite checks passed; actual relative Wilson estimate remains open',
              'score_claim': 'none',
              'original_N36_Wilson_integral_evaluated': False,
              'auxiliary_thermal_system_dimension': 128}
    serialized = json.dumps(result, indent=2, sort_keys=True) + '\n'
    destination = ROOT / 'actual_source_relative_boundary_certificate.json'
    if args.check:
        assert destination.read_text() == serialized, 'certificate mismatch'
    else:
        destination.write_text(serialized)
    print(json.dumps({'scientific_groups_passed': len(groups),
                      'scientific_internal_assertions': science_assertions,
                      'source_files_verified': pins['source_count'],
                      'score_claim': 'none'}))


if __name__ == '__main__':
    main()
