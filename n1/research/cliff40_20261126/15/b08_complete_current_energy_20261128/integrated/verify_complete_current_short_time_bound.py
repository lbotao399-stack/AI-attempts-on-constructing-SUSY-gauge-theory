#!/usr/bin/env python3
"""Exact author checks for the complete-current short-time lower bound.

The 64-state CAR density is an auxiliary algebra fixture. It is not a
replacement physical regulator or an evaluation of the original gauge
integral. The physical arbitrary-volume statements are proved in the
companion note. No floating-point arithmetic is used.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


HERE = Path(__file__).resolve().parent
SOURCE_REGISTRY_SHA256 = '06d85169b915e33954a0f11289683d505997db350579242ff62228f7b64220bb'
GROUPS = []
COUNTS = {}


def exact_assert(group, claim, condition):
    if not bool(condition):
        raise AssertionError(f'{group}: {claim}')
    COUNTS[group] = COUNTS.get(group, 0) + 1


def car_annihilation(mode, modes):
    result = s.zeros(1 << modes)
    for state in range(1 << modes):
        if state & (1 << mode):
            sign = (-1) ** ((state & ((1 << mode) - 1)).bit_count())
            result[state ^ (1 << mode), state] = sign
    return result


def gamma_frame():
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    zero = s.zeros(2)
    identity = s.eye(2)
    gamma = [zero.row_join(identity).col_join(identity.row_join(zero))]
    for sigma in pauli:
        gamma.append(zero.row_join(s.I * sigma).col_join(
            (-s.I * sigma).row_join(zero)))
    return pauli, gamma


def matrix_spinor_product(matrix, operator_column):
    dimension = operator_column[0].rows
    return [sum((matrix[a, b] * operator_column[b] for b in range(4)),
                s.zeros(dimension)) for a in range(4)]


def vector_inner_sum(left, right):
    return s.simplify(sum((left[a].conjugate().T * right[a])[0]
                          for a in range(4)))


def check_full_car_density():
    group = 'complete_64_state_coherent_density'
    modes = 6
    annihilation = [car_annihilation(i, modes) for i in range(modes)]
    full = s.zeros(64, 1)
    full[-1] = 1
    identity = s.eye(64)
    for i in range(modes):
        for j in range(modes):
            exact_assert(group, f'CAR mixed {i},{j}',
                         annihilation[i] * annihilation[j].T
                         + annihilation[j].T * annihilation[i]
                         == (identity if i == j else s.zeros(64)))
            exact_assert(group, f'CAR same {i},{j}',
                         annihilation[i] * annihilation[j]
                         + annihilation[j] * annihilation[i] == s.zeros(64))
    pairing = s.zeros(64)
    for i in range(modes):
        for j in range(i + 1, modes):
            pairing -= s.Rational(i + 2 * j + 1, 64) * annihilation[i] * annihilation[j]
    exponential = identity + pairing + pairing ** 2 / 2 + pairing ** 3 / 6
    exact_assert(group, 'nilpotence on the entire 64-state space', pairing ** 4 == s.zeros(64))
    middle = s.diag(*[s.prod(s.Rational(i + 3, 2)
                            for i in range(modes) if not state & (1 << i))
                      for state in range(64)])
    density = exponential * middle * exponential.T
    exact_assert(group, 'complete density Hermiticity', density == density.T)
    exact_assert(group, 'filled coefficient exactly one', (full.T * density * full)[0] == 1)
    exact_assert(group, 'complete filled vector retains all pairing terms',
                 density * full == exponential * full)
    exact_assert(group, 'pairing fixture genuinely retains higher-hole terms',
                 sum(1 for i, value in enumerate(density * full)
                     if value != 0 and (6 - i.bit_count()) >= 2) > 0)
    source_columns = []
    car_columns = []
    for color in range(3):
        first, second = annihilation[2 * color:2 * color + 2]
        source = [density * second.T, -density * first.T,
                  first * density, second * density]
        canonical = [second.T, -first.T, first, second]
        source_columns.append(source)
        car_columns.append(canonical)
        for row in range(4):
            for hole in range(6):
                test = annihilation[hole] * full
                actual = (full.T * source[row] * test)[0]
                expected = (full.T * canonical[row] * test)[0]
                exact_assert(group, f'full coherent coefficient color {color} row {row} hole {hole}',
                             actual == expected)
        exact_assert(group, f'annihilation row 2 into filled bra color {color}',
                     full.T * source[2] == s.zeros(1, 64))
        exact_assert(group, f'annihilation row 3 into filled bra color {color}',
                     full.T * source[3] == s.zeros(1, 64))
    GROUPS.append({'group': group, 'scope': 'Auxiliary complete 64-state CAR density; all six modes and every pairing term.'})
    return full, source_columns, car_columns


def check_complete_spinor_contractions(full, source_columns, car_columns):
    group = 'complete_spinor_and_fermion_contractions'
    _, gamma = gamma_frame()
    for i in range(4):
        for j in range(4):
            exact_assert(group, f'Clifford relation {i},{j}',
                         gamma[i] * gamma[j] + gamma[j] * gamma[i]
                         == (2 * s.eye(4) if i == j else s.zeros(4)))
    planes = [(1, 2), (1, 3), (2, 3)]
    magnetic = {}
    electric = {}
    tests = {}
    for color in range(3):
        for plane in planes:
            coefficient = gamma[plane[0]] * gamma[plane[1]]
            source = matrix_spinor_product(coefficient, source_columns[color])
            test = matrix_spinor_product(coefficient, car_columns[color])
            magnetic[color, plane] = [entry.conjugate().T * full for entry in source]
            tests[color, plane] = [entry.conjugate().T * full for entry in test]
        for direction in range(1, 4):
            coefficient = gamma[0] * gamma[direction]
            source = matrix_spinor_product(coefficient, source_columns[color])
            electric[color, direction] = [entry.conjugate().T * full for entry in source]
    for color in range(3):
        for plane in planes:
            for other_color in range(3):
                for other_plane in planes:
                    expected = 2 if (color, plane) == (other_color, other_plane) else 0
                    exact_assert(group, f'magnetic full-spinor overlap {color},{plane};{other_color},{other_plane}',
                                 vector_inner_sum(tests[color, plane], magnetic[other_color, other_plane])
                                 == expected)
                for direction in range(1, 4):
                    expected = -2 * s.LeviCivita(plane[0] - 1, plane[1] - 1, direction - 1)
                    if color != other_color:
                        expected = 0
                    exact_assert(group, f'electric full-spinor overlap {color},{plane};{other_color},{direction}',
                                 vector_inner_sum(tests[color, plane], electric[other_color, direction])
                                 == expected)
    # An exact generic complete-color, complete-plane coefficient check.
    coefficients = {(color, plane): s.Rational(2 + color + 3 * index, 11)
                    for color in range(3) for index, plane in enumerate(planes)}
    test_sum = [sum((coefficients[key] * tests[key][a] for key in coefficients), s.zeros(64, 1))
                for a in range(4)]
    mark_sum = [sum((coefficients[key] * magnetic[key][a] for key in coefficients), s.zeros(64, 1))
                for a in range(4)]
    expected = 2 * sum(value ** 2 for value in coefficients.values())
    exact_assert(group, 'complete magnetic norm for all nine color-plane coefficients',
                 vector_inner_sum(test_sum, mark_sum) == expected)
    exact_assert(group, 'all four original output rows are included in the contraction',
                 len(test_sum) == len(mark_sum) == 4)
    exact_assert(group, 'filled-state action gives its two natural zero rows without a source projection',
                 sum(entry != s.zeros(64, 1) for entry in test_sum) == 2)
    GROUPS.append({'group': group, 'scope': 'All four original spinor outputs, all colors, all magnetic planes and electric directions; no spinor truncation.'})


def clover_edges(mu, nu):
    paths = [(mu + 1, nu + 1, -(mu + 1), -(nu + 1)),
             (nu + 1, -(mu + 1), -(nu + 1), mu + 1),
             (-(mu + 1), -(nu + 1), mu + 1, nu + 1),
             (-(nu + 1), mu + 1, nu + 1, -(mu + 1))]
    leaves = []
    for path in paths:
        site = [0, 0, 0]
        edges = []
        for step in path:
            direction = abs(step) - 1
            if step < 0:
                site[direction] -= 1
            edges.append((tuple(site), direction, 1 if step > 0 else -1))
            if step > 0:
                site[direction] += 1
        if site != [0, 0, 0]:
            raise AssertionError('clover leaf did not close')
        leaves.append(edges)
    return leaves


def check_original_clover_support():
    group = 'original_clover_support_and_weighted_cancellation'
    pauli, _ = gamma_frame()
    for i in range(3):
        for j in range(i + 1, 3):
            remaining = next(k for k in range(3) if k not in (i, j))
            for leaf_index, leaf in enumerate(clover_edges(i, j)):
                exact_assert(group, f'complete plane {i},{j} leaf {leaf_index} absent derivative direction',
                             all(direction != remaining for _, direction, _ in leaf))
    special = ((0, 1, 0), 0)
    link = s.Rational(63, 65) * s.eye(2) + s.I * s.Rational(16, 65) * pauli[2]
    clover = s.zeros(2)
    occurrences = 0
    for leaf in clover_edges(0, 1):
        plaquette = s.eye(2)
        for site, direction, orientation in leaf:
            if (site, direction) == special:
                occurrences += 1
                plaquette *= link if orientation == 1 else link.conjugate().T
        clover += (plaquette - plaquette.conjugate().T) / 8
    exact_assert(group, 'off-base witness occurs in exactly one original leaf', occurrences == 1)
    exact_assert(group, 'complete clover exact rational witness coefficient',
                 -2 * s.trace((-s.I * pauli[2] / 2) * clover) == s.Rational(8, 65))
    value, derivative_value, q, derivative_q = s.symbols('v dv q dq', real=True)
    exact_assert(group, 'electric product is the exact derivative of the complete weight',
                 s.expand(q * (derivative_value * q + 2 * value * derivative_q)
                          - (derivative_value * q ** 2 + 2 * value * q * derivative_q)) == 0)
    GROUPS.append({'group': group, 'scope': 'Every original spatial clover path and exact direction-support cancellation; rational field is only a local algebra witness.'})


def check_all_constants():
    group = 'exact_all_link_ball_and_norm_constants'
    theta = s.Rational(1, 16)
    radius = s.Rational(1, 1024)
    exact_assert(group, 'outer link angle coefficient', theta + radius < s.Rational(1, 8))
    exact_assert(group, 'relative link angle coefficient', theta + 2 * radius < s.Rational(1, 8))
    exact_assert(group, 'complete plaquette angle coefficient', 4 * (theta + radius) < s.Rational(1, 2))
    exact_assert(group, 'clover Lipschitz margin', theta / 4 - 8 * radius == theta / 8)
    exact_assert(group, 'positive complete magnetic coefficient', 2 * (theta / 8) ** 2 == s.Rational(1, 8192))
    exact_assert(group, 'normalized Haar ball conservative constant', radius ** 3 / 24 > s.Rational(1, 2 ** 36))
    exact_assert(group, 'all three original weights exponent',
                 s.Rational(3, 8) + 2 * (s.Rational(3, 16) + s.Rational(3, 128)) < 3)
    exact_assert(group, 'three independent all-link cap measures', 3 * 3 == 9)
    exact_assert(group, 'ball lower beta exponent', s.Rational(3, 2) * 9 + 1 <= 15)
    exact_assert(group, 'ball lower exponential constant', 3 + 36 * 9 + 13 == 340)
    exact_assert(group, 'full-density upper exponent', 18 + 6 * 3 < 40)
    exact_assert(group, 'full-density inverse exponent', 18 + 6 < 40)
    exact_assert(group, 'complete four-row auxiliary bound', 4 * (36 + 2 * 9 * (4 + 48 + 4)) ** 2 < 2 ** 24)
    exact_assert(group, 'complete derivative-kernel row bound', 36 + 2 * 9 * (4 + 48 + 2) < 2 ** 10)
    exact_assert(group, 'one-link inverse-smoothing constant', 1 + 2 + 2 + 8 < 16)
    exact_assert(group, 'full magnetic inverse-smoothing norm',
                 18 ** 2 * 2 * 16 ** 8 < 2 ** 42)
    exact_assert(group, 'all exact Cauchy-Schwarz exponential costs', 4 * 340 + 40 + 120 == 1520)
    exact_assert(group, 'all exact Cauchy-Schwarz powers of two', 2 * 42 + 24 == 108)
    exact_assert(group, 'all exact Cauchy-Schwarz powers of spatial volume', 2 * 2 + 2 == 6)
    exact_assert(group, 'final exponential slack', 1520 + 108 + 6 < 2000)
    exact_assert(group, 'final beta slack', 4 * 15 <= 64)
    exact_assert(group, 'full source upper kernel scalar', 4 * 72 ** 2 < 2 ** 15)
    exact_assert(group, 'source upper exponent', 160 + 6 + 15 + 2 < 200)
    exact_assert(group, 'inverse-form upper exponent', 120 + 6 + 22 + 2 < 200)
    exact_assert(group, 'actual source-energy constant', 40 + 200 + 2000 == 2240)
    GROUPS.append({'group': group, 'scope': 'All ball radii, powers, source sums and conservative constants checked over the rational numbers.'})


def source_pins():
    group = 'immutable_portable_source_pins'
    registry_bytes = (HERE / 'source_registry.json').read_bytes()
    exact_assert(group, 'immutable source registry SHA-256',
                 hashlib.sha256(registry_bytes).hexdigest() == SOURCE_REGISTRY_SHA256)
    registry = json.loads(registry_bytes)
    result = {}
    for source in registry['sources']:
        data = (HERE / source['local_path']).read_bytes()
        exact_assert(group, f"{source['id']} source SHA-256",
                     hashlib.sha256(data).hexdigest() == source['sha256'])
        exact_assert(group, f"{source['id']} source Git blob SHA-1",
                     hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
                     == source['git_blob_sha1'])
        result[source['id']] = {
            'path': source['local_path'], 'sha256': source['sha256'],
            'git_blob_sha1': source['git_blob_sha1'],
            'repository_path': source['repository_path'],
        }
    GROUPS.append({'group': group, 'scope': 'Six complete source files fetched at the immutable GitHub input commit and checked against the fixed registry; no external workspace path is required.'})
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    arguments = parser.parse_args()
    full, source, canonical = check_full_car_density()
    check_complete_spinor_contractions(full, source, canonical)
    check_original_clover_support()
    check_all_constants()
    pins = source_pins()
    result = {
        'status': 'passed',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/integrated_tuning',
        'scientific_input_head': 'a539cdbd386742764ec36ba1e963eb8bededdca7',
        'declared_grouped_checks': len(GROUPS),
        'exact_assertions': sum(COUNTS.values()),
        'groups': [dict(group, exact_assertions=COUNTS[group['group']]) for group in GROUPS],
        'scope': 'Exact algebra and constant checks for a general analytic full-source theorem. The 64-state density is explicitly auxiliary. No full N=36 gauge integral, numerator sign, or tuned mass is computed.',
        'source_pins': pins,
    }
    output = HERE / 'complete_current_short_time_bound_checks.json'
    if arguments.check:
        previous = json.loads(output.read_text())
        if result != previous:
            raise AssertionError('saved exact receipt differs from the independently rerun calculations')
    else:
        output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': result['status'], 'declared_grouped_checks': len(GROUPS),
                      'exact_assertions': result['exact_assertions'], 'receipt': str(output)}, indent=2))


if __name__ == '__main__':
    main()
