#!/usr/bin/env python3
"""Exact finite checks for the complete theta charge/source conventions.

All eight fundamental probe rows and all twelve physical Majorana rows
are retained in the one-cell fixtures. A separate complete 2^4 link
configuration gives an explicit noninteger clover charge. These finite
checks do not evaluate the interacting gauge integral or a continuum limit.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from pathlib import Path

import sympy as s
from sympy.physics.matrices import msigma
from sympy.polys.domains import QQ_I

HERE = Path(__file__).resolve().parent
CHECKS = []


def check(name, value):
    if not value:
        raise AssertionError(name)
    CHECKS.append(name)


def simple(value):
    return value.applyfunc(s.expand) if isinstance(value, s.MatrixBase) else s.expand(value)


def equal(left, right):
    return simple(left - right) == s.zeros(*left.shape)


def matrix_inertia(matrix):
    """Exact Hermitian congruence with one- or two-row pivots, no truncation."""
    a = [[QQ_I.convert(s.expand(v)) for v in row] for row in matrix.tolist()]
    positive = negative = zero = 0
    while a:
        n = len(a)
        diagonal = next((i for i in range(n) if a[i][i]), None)
        if diagonal is not None:
            order = [diagonal] + [i for i in range(n) if i != diagonal]
            a = [[a[i][j] for j in order] for i in order]
            pivot = a[0][0]
            assert pivot.y == 0
            positive += int(pivot.x > 0)
            negative += int(pivot.x < 0)
            a = [[a[i][j] - a[i][0] * a[0][j] / pivot
                  for j in range(1, n)] for i in range(1, n)]
            continue
        pair = next(((i, j) for i in range(n) for j in range(i + 1, n)
                     if a[i][j]), None)
        if pair is None:
            zero += n
            break
        order = list(pair) + [i for i in range(n) if i not in pair]
        a = [[a[i][j] for j in order] for i in order]
        upper, lower = a[0][1], a[1][0]
        assert upper.x == lower.x and upper.y == -lower.y
        positive += 1
        negative += 1
        a = [[a[i][j] - a[i][0] * a[1][j] / lower
              - a[i][1] * a[0][j] / upper
              for j in range(2, n)] for i in range(2, n)]
    return positive, negative, zero


def index(matrix):
    p, n, z = matrix_inertia(matrix)
    return 0 if z else (n - p) // 2


def selected_charge(values):
    ordered = sorted(values)
    assert len(ordered) == 16
    return ordered[7] if ordered[7] > 0 else ordered[8] if ordered[8] < 0 else 0


def clifford():
    gamma = [s.diag(1, 1, -1, -1)]
    for j in (1, 2, 3):
        gamma.append(s.BlockMatrix([[s.zeros(2), s.I * msigma(j)],
                                    [-s.I * msigma(j), s.zeros(2)]]).as_explicit())
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    charge = s.BlockMatrix([[s.zeros(2), epsilon],
                            [epsilon, s.zeros(2)]]).as_explicit()
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    check('complete Clifford and Majorana pairing conventions',
          all(g.H == g and g.T * charge == -charge * g for g in gamma)
          and all(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                  == 2 * int(i == j) * s.eye(4)
                  for i in range(4) for j in range(4))
          and gamma5.H == gamma5 and gamma5**2 == s.eye(4))
    lift = s.I * gamma[0]
    check('physical parity phase and Berezin orientation',
          lift.T * charge * lift == charge and lift.det() == 1)
    check('omitting physical parity i has the wrong pairing',
          gamma[0].T * charge * gamma[0] == -charge)
    return gamma, gamma5, charge


def quaternion(real, vector):
    return simple(real * s.eye(2) + s.I * sum(
        (vector[i] * msigma(i + 1) for i in range(3)), s.zeros(2)))


def wilson(gamma, links, signs, mass):
    color = links[0].rows
    answer = (mass + 4) * s.eye(4 * color)
    for g, u, sign in zip(gamma, links, signs):
        answer -= s.Rational(1, 2) * sign * (
            s.kronecker_product(s.eye(4) - g, u)
            + s.kronecker_product(s.eye(4) + g, u.H))
    return simple(answer)


def adjoint(u):
    generators = [-s.I * msigma(i) / 2 for i in (1, 2, 3)]
    return s.Matrix(3, 3, lambda i, j: s.expand(
        -2 * s.trace(generators[i] * u * generators[j] * u.H)))


def source_coefficients(matrix, normalization):
    n = matrix.rows
    entries = [[QQ_I.convert(s.expand(v)) for v in row]
               for row in matrix.tolist()]

    @lru_cache(None)
    def pfaffian(rows):
        if not rows:
            return QQ_I.one
        first = rows[0]
        return sum(((-1)**(j + 1) * entries[first][rows[j]]
                    * pfaffian(rows[1:j] + rows[j + 1:])
                    for j in range(1, len(rows))), QQ_I.zero)

    norm = QQ_I.convert(normalization)
    answer = {}
    for mask in range(1 << n):
        source = tuple(i for i in range(n) if mask & (1 << i))
        if len(source) % 2:
            continue
        remaining = tuple(i for i in range(n) if i not in source)
        inversions = sum(j > i for j in remaining for i in source)
        exponent = len(remaining) // 2 + len(source) * (len(source) - 1) // 2 + inversions
        answer[mask] = (-1)**exponent * pfaffian(remaining) / norm
    return answer


def probe_and_source_checks(gamma, gamma5, charge):
    links = [quaternion(s.Rational(3, 5), (s.Rational(4, 5), 0, 0)),
             quaternion(s.Rational(5, 13), (0, s.Rational(12, 13), 0)),
             quaternion(s.Rational(8, 17), (0, 0, s.Rational(15, 17))),
             quaternion(s.Rational(1, 2), (s.Rational(1, 2),) * 3)]
    check('four exact compact links retain noncommuting color',
          all(equal(u.H * u, s.eye(2)) and s.expand(u.det()) == 1 for u in links)
          and not equal(links[0] * links[1], links[1] * links[0]))
    gauge = quaternion(s.Rational(1, 2), (s.Rational(1, 2),) * 3)
    gauge_full = s.kronecker_product(s.eye(4), gauge)
    parity = s.kronecker_product(gamma[0], s.eye(2))
    g5 = s.kronecker_product(gamma5, s.eye(2))
    reflected = [links[0]] + [u.H for u in links[1:]]
    choices = list(product((-1, 1), repeat=4))
    kernels = {}
    values = {}
    for signs in choices:
        h = simple(g5 * (wilson(gamma, links, signs, 0) - s.eye(8)))
        hp = simple(g5 * (wilson(gamma, reflected, signs, 0) - s.eye(8)))
        hg = simple(g5 * (wilson(gamma, [simple(gauge * u * gauge.H) for u in links], signs, 0) - s.eye(8)))
        check('full 8-row gauge covariance for probe ' + str(signs),
              h.H == h and equal(hg, gauge_full * h * gauge_full.H))
        check('full 8-row parity for probe ' + str(signs),
              equal(hp, -parity * h * parity) and index(hp) == -index(h))
        kernels[signs] = h
        values[signs] = index(h)
    twist = (-1, 1, -1, 1)
    twisted = [v * u for v, u in zip(twist, links)]
    check('flat center permutes every complete boundary-sign kernel',
          all(equal(simple(g5 * (wilson(gamma, twisted, signs, 0) - s.eye(8))),
                    kernels[tuple(v * w for v, w in zip(twist, signs))])
              for signs in choices))
    check('declared integer charge survives center and parity',
          selected_charge(list(values.values())) == selected_charge(
              [values[tuple(v * w for v, w in zip(twist, signs))] for signs in choices])
          and selected_charge([-v for v in values.values()]) == -selected_charge(list(values.values())))

    lift = s.kronecker_product(s.I * gamma[0], s.eye(3))
    full_charge = s.kronecker_product(charge, s.eye(3))
    physical = [adjoint(u) for u in links]
    physical_reflected = [adjoint(u) for u in reflected]
    matrix = simple(full_charge * wilson(gamma, physical, (-1, 1, 1, 1), 0))
    matrix_p = simple(full_charge * wilson(gamma, physical_reflected, (-1, 1, 1, 1), 0))
    check('complete thermal Majorana parity congruence',
          matrix.T == -matrix and matrix_p.T == -matrix_p
          and equal(lift.T * matrix_p * lift, matrix) and lift.det() == 1)
    # The declared orientation is the full Pf(C). In spin-first order it
    # is minus one; retaining this sign makes a scalar positive D positive.
    normalized_c = source_coefficients(full_charge, 1)[0]
    check('complete fixed Majorana orientation', normalized_c == -QQ_I.one)
    coefficients = source_coefficients(matrix, -1)
    reflected_coefficients = source_coefficients(matrix_p, -1)
    phases = [QQ_I.convert(lift[i, i]) for i in range(12)]
    for mask, coefficient in coefficients.items():
        phase = QQ_I.one
        for i in range(12):
            if mask & (1 << i):
                phase *= phases[i]
        if reflected_coefficients[mask] != phase * coefficient:
            raise AssertionError('full source parity mask ' + str(mask))
    check('all 2048 even physical source coefficients obey parity',
          len(coefficients) == 2048 and len(reflected_coefficients) == 2048)

    # Independent finite check of the companion all-source singular-value
    # comparison, including a complex-mass nonnormal full physical operator.
    u, r = s.Rational(1, 10), s.Rational(1, 5)
    shift = 2*u + r
    complex_mass = -u + s.I/7
    d = wilson(gamma, physical, (-1, 1, 1, 1), complex_mass)
    shifted = d + shift*s.eye(12)
    check('complete complex-mass fixture is nonnormal',
          not equal(d.H*d, d*d.H))
    accretive = simple((d.H+d)/2 + u*s.eye(12))
    comparison = simple(shifted.H*shifted - d.H*d - r*r*s.eye(12))
    check('exact full singular-value comparison is positive',
          matrix_inertia(accretive)[1] == 0
          and matrix_inertia(comparison)[1] == 0)
    complex_coefficients = source_coefficients(simple(full_charge*d), -1)
    shifted_vacuum = source_coefficients(simple(full_charge*shifted), -1)[0]

    def absolute_fourth(value):
        return (value.x*value.x + value.y*value.y)**2

    denominator_fourth = absolute_fourth(shifted_vacuum)
    for mask, coefficient in complex_coefficients.items():
        k = mask.bit_count()//2
        if not absolute_fourth(coefficient)*QQ_I.convert(r).x**(4*k) <= denominator_fourth:
            raise AssertionError('shifted full source domination mask '+str(mask))
    check('all 2048 even source minors obey the shifted vacuum bound',
          len(complex_coefficients) == 2048 and denominator_fourth > 0)

    # Genuine one-cell thermal Wilson fixture with eight physical zero rows:
    # temporal fundamental link i sigma3, all spatial links identity.
    zero_links = [s.I * msigma(3), s.eye(2), s.eye(2), s.eye(2)]
    zero_matrix = simple(full_charge * wilson(gamma, [adjoint(u) for u in zero_links], (-1, 1, 1, 1), 0))
    zero_coefficients = source_coefficients(zero_matrix, -1)
    check('physical thermal zero modes retain every saturated source coefficient',
          zero_matrix.rank() == 4 and zero_coefficients[0] == QQ_I.zero
          and zero_coefficients[(1 << 12) - 1] != QQ_I.zero
          and any(mask.bit_count() == 8 and value for mask, value in zero_coefficients.items())
          and len(zero_coefficients) == 2048)
    return {'probe_rows': 8, 'probe_boundary_choices': 16,
            'physical_majorana_rows': 12, 'even_source_coefficients': 2048,
            'nonzero_source_coefficients_in_regular_fixture': sum(bool(v) for v in coefficients.values()),
            'zero_fixture_rank': 4,
            'nonzero_source_coefficients_in_zero_fixture': sum(bool(v) for v in zero_coefficients.values()),
            'complex_mass': str(complex_mass), 'comparison_u': str(u),
            'comparison_r': str(r), 'comparison_shift': str(shift),
            'minor_domination_coefficient_count': len(complex_coefficients),
            'individual_fixture_indices': [values[x] for x in choices],
            'selected_fixture_charge': selected_charge(list(values.values()))}


def selection_checks():
    cases = [[2] * 16, [-2] * 16, [-3] * 8 + [2] * 8,
             [-3] * 7 + [2] * 9, [-3] * 9 + [2] * 7,
             [-4] * 6 + [0] * 4 + [3] * 6,
             list(range(-8, 8)), [4, 0, 0, 1] * 4]
    expected = [2, -2, 0, 2, -3, 0, 0, 0]
    check('all three integer-selection branches and boundaries',
          [selected_charge(v) for v in cases] == expected)
    check('oddness and permutation invariance of finite selection cases',
          all(selected_charge([-x for x in v]) == -selected_charge(v)
              and selected_charge(v[5:] + v[:5]) == selected_charge(v)
              for v in cases))
    check('half spectral asymmetry and singular convention',
          index(s.diag(1, 2, 3, 4, 5, 6, -1, -2)) == -2
          and index(s.diag(1, 2, 3, 4, 5, 6, -1, 0)) == 0)
    # This polynomial identity holds before choosing any momentum or period.
    c = s.symbols('c0:4')
    left = sum(1 - v*v for v in c) + (sum(1 - v for v in c) - 1)**2
    right = 1 + 2 * sum((1 - c[i]) * (1 - c[j]) for i, j in combinations(range(4), 2))
    check('exact all-momentum free-kernel square identity', s.expand(left - right) == 0)
    return {'declared_selection_cases': len(cases), 'expected_charges': expected}


def clover_counterexample():
    pool = [s.eye(2), -s.eye(2)] + [s.I * msigma(j) for j in (1, 2, 3)] + [-s.I * msigma(j) for j in (1, 2, 3)]
    pool += [quaternion(s.Rational(1, 2), tuple(s.Rational(v, 2) for v in signs))
             for signs in product((-1, 1), repeat=3)]
    sites = list(product(range(2), repeat=4))
    identifiers = [12, 13, 1, 8, 15, 12, 9, 15, 11, 6, 4, 9, 4, 3, 8, 4,
                   9, 3, 2, 10, 15, 3, 11, 13, 10, 6, 15, 14, 8, 1, 0, 2,
                   12, 0, 15, 10, 7, 10, 2, 6, 7, 7, 4, 14, 2, 2, 10, 15,
                   3, 9, 9, 3, 10, 6, 9, 14, 2, 12, 10, 7, 9, 5, 6, 5]
    links = {(x, mu): pool[identifiers[4 * k + mu]]
             for k, x in enumerate(sites) for mu in range(4)}
    check('complete 2^4 compact gauge fixture',
          len(links) == 64 and all(equal(u.H * u, s.eye(2)) and s.expand(u.det()) == 1 for u in pool))

    def step(x, mu, sign):
        y = list(x)
        y[mu] = (y[mu] + sign) % 2
        return tuple(y)

    def loop(x, path):
        answer = s.eye(2)
        for mu, sign in path:
            if sign > 0:
                answer = answer * links[x, mu]
                x = step(x, mu, sign)
            else:
                x = step(x, mu, sign)
                answer = answer * links[x, mu].H
        return simple(answer)

    def curvature(x, mu, nu):
        leaves = [((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
                  ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
                  ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
                  ((nu, -1), (mu, 1), (nu, 1), (mu, -1))]
        return sum((p - p.H for p in [loop(x, path) for path in leaves]), s.zeros(2)) / 8

    total = 0
    for x in sites:
        f = {(mu, nu): curvature(x, mu, nu) for mu, nu in combinations(range(4), 2)}
        total -= s.trace(f[0, 1] * f[2, 3] - f[0, 2] * f[1, 3] + f[0, 3] * f[1, 2]) / 4
    total = s.expand(total)
    check('original four-leaf clover gives exact noninteger charge', total == -s.Rational(9, 128))
    check('noninteger magnitude follows from pi greater than three',
          0 < abs(total) / 9 < 1)
    return {'periods': [2, 2, 2, 2], 'complete_link_count': 64,
            'clover_leaves_per_plane': 4, 'clover_charge_times_pi_squared': str(total),
            'clover_charge': '-9/(128*pi^2)', 'ordered_link_pool_indices': identifiers}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    gamma, gamma5, charge = clifford()
    result = {'scientific_parent': '441e3e58991506885146b25f1708432528c0c093',
              'author': 'ChatGPT, GPT-6 Astra Pro, /root/theta_lattice',
              'scope': 'Exact declared finite identities only; no physical integral, rough-field locality, interacting anomaly, continuum limit or score is certified.',
              'full_probe_and_sources': probe_and_source_checks(gamma, gamma5, charge),
              'integer_selection': selection_checks(),
              'clover_counterexample': clover_counterexample()}
    result['checks'] = CHECKS
    result['declared_check_count'] = len(CHECKS)
    result['program_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['proof_sha256'] = hashlib.sha256((HERE / 'integer_theta_extension.md').read_bytes()).hexdigest()
    path = HERE / 'integer_theta_certificate.json'
    encoded = json.dumps(result, ensure_ascii=False, indent=2) + '\n'
    if args.write:
        path.write_text(encoded)
    else:
        if path.read_text() != encoded:
            raise AssertionError('frozen certificate differs')
    print(json.dumps({'passed': True, 'declared_checks': len(CHECKS),
                      'complete_even_source_coefficients': 2048,
                      'clover_charge': '-9/(128*pi^2)',
                      'mode': 'write' if args.write else 'read-only replay'}))


if __name__ == '__main__':
    main()
