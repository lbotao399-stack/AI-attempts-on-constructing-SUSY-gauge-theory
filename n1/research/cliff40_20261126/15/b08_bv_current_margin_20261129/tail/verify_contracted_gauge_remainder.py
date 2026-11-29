#!/usr/bin/env python3
"""Exact finite checks for the disjoint-staple character remainder.

Default execution is read-only. --write-certificate creates the receipt.
No physical signed center, Haar current norm, or endpoint is calculated.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha1, sha256
from itertools import product
import json
from math import factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent
COUNTS = defaultdict(int)
ZERO = (0, 0, 0, 0)


def check(group, condition):
    COUNTS[group] += 1
    if not condition:
        raise AssertionError((group, COUNTS[group]))


def clean(p):
    return {e: c for e, c in p.items() if c}


def add(*polynomials):
    out = defaultdict(Fraction)
    for p in polynomials:
        for e, c in p.items():
            out[e] += c
    return clean(out)


def scale(p, a):
    return clean({e: c * a for e, c in p.items()})


def mul(p, q):
    out = defaultdict(Fraction)
    for e, a in p.items():
        for f, b in q.items():
            out[tuple(x + y for x, y in zip(e, f))] += a * b
    return clean(out)


def power(p, n):
    out = {ZERO: Fraction(1)}
    for _ in range(n):
        out = mul(out, p)
    return out


def linear(v):
    return {tuple(int(i == j) for i in range(4)): a
            for j, a in enumerate(v) if a}


def haar(p):
    total = Fraction(0)
    for e, c in p.items():
        if any(a % 2 for a in e):
            continue
        k = tuple(a // 2 for a in e)
        value = Fraction(1, 4 ** sum(k) * factorial(sum(k) + 1))
        for a, b in zip(e, k):
            value *= Fraction(factorial(a), factorial(b))
        total += c * value
    return total


def series_mul(a, b, order):
    out = [{} for _ in range(order + 1)]
    for n in range(order + 1):
        out[n] = add(*(mul(a[j], b[n-j]) for j in range(n + 1)))
    return out


def exp_series(p, order):
    return [scale(power(p, n), Fraction(1, factorial(n)))
            for n in range(order + 1)]


def scalar_series_mul(a, b, order):
    return [sum((a[j] * b[n-j] for j in range(n + 1)), Fraction(0))
            for n in range(order + 1)]


def check_inputs():
    manifest = json.loads((HERE / 'source_provenance.json').read_text())
    check('pinned_inputs', manifest['input_commit'] ==
          'de25a119e610177b1b97456b57e6f7380c62cc61')
    check('pinned_inputs', manifest['input_tree'] ==
          '0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef')
    for row in manifest['inputs']:
        data = (HERE / row['copied_as']).read_bytes()
        check('pinned_inputs', len(data) == row['bytes'])
        check('pinned_inputs', sha256(data).hexdigest() == row['sha256'])
        check('pinned_inputs', sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
              == row['git_blob'])
    return manifest


def check_geometry():
    for n in (3, 6):
        points = list(product(range(n), repeat=4))
        selected = {x for x in points if sum(x[1:]) % 3 == 0}
        incidence = defaultdict(int)
        incident = remaining = 0
        for x in points:
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    edge_points = []
                    if mu == 0:
                        y = list(x)
                        y[nu] = (y[nu] + 1) % n
                        edge_points = [x, tuple(y)]
                    occupants = [y for y in edge_points if y in selected]
                    check('disjoint_temporal_geometry', len(occupants) <= 1)
                    if occupants:
                        incident += 1
                        incidence[occupants[0]] += 1
                    else:
                        remaining += 1
        check('disjoint_temporal_geometry', len(selected) == n ** 4 // 3)
        check('disjoint_temporal_geometry', all(incidence[x] == 6 for x in selected))
        check('disjoint_temporal_geometry', incident == 2 * n ** 4)
        check('disjoint_temporal_geometry', remaining == 4 * n ** 4)
    check('disjoint_temporal_geometry',
          (36 ** 4 // 3, 2 * 36 ** 4, 4 * 36 ** 4)
          == (559872, 3359232, 6718464))


def check_product_and_trajectory():
    # Exact product identities include signed finite factors.
    factors = [Fraction(2, 3), Fraction(-3, 5), Fraction(5, 7), Fraction(1, 11)]
    originals = [Fraction(3, 4), Fraction(1, 5), Fraction(6, 7), Fraction(2, 11)]
    actual = Fraction(1)
    finite = Fraction(1)
    for a, b in zip(originals, factors):
        actual *= a
        finite *= b
    expansion = Fraction(0)
    for i in range(4):
        term = originals[i] - factors[i]
        for j in range(4):
            if j < i:
                term *= factors[j]
            elif j > i:
                term *= originals[j]
        expansion += term
    check('product_and_trajectory_bounds', expansion == actual - finite)

    # The positive difference-of-powers evaluation is exact.
    for count in range(1, 13):
        for a, b in ((Fraction(1, 17), Fraction(1, 101)),
                     (Fraction(7, 29), Fraction(2, 53))):
            geom = b * sum(((a+b) ** j * a ** (count-1-j)
                            for j in range(count)), Fraction(0))
            check('product_and_trajectory_bounds', geom == (a+b) ** count - a ** count)

    # Every uniform numerical constant in equations (14)--(16b) is
    # checked at the worst allowed integer; monotonicity is explicit
    # in the proof. This does not numerically estimate the Bessel tail.
    check('product_and_trajectory_bounds', Fraction(6, 5) ** 3 < Fraction(6, 5) ** 4)
    check('product_and_trajectory_bounds', 6 * (Fraction(6, 5) + Fraction(5, 1296))
          == Fraction(7801, 1080) < 9)
    check('product_and_trajectory_bounds', Fraction(1, 36 ** 104) < Fraction(1, 1296))
    check('product_and_trajectory_bounds', Fraction(4, 36 ** 124) < Fraction(1, 2))
    check('product_and_trajectory_bounds', 11 < 36)
    check('product_and_trajectory_bounds', Fraction(12, 36 ** 116) < Fraction(1, 2))

    for n in (36, 39, 72):
        # Rational upper q=N^-128 suffices for these strict safety
        # inequalities; the actual inherited q is smaller.
        q = Fraction(1, n ** 128)
        eta = n ** 8 * q
        check('product_and_trajectory_bounds', 0 < eta < 1)
        check('product_and_trajectory_bounds', 6 * n ** 4 * eta < Fraction(1, 2))
        check('product_and_trajectory_bounds', 12 * n ** 4 * eta < Fraction(1, 2))
        check('product_and_trajectory_bounds',
              6 * n ** 4 * eta / (1 - 6 * n ** 4 * eta)
              < Fraction(12, n ** 116))
        check('product_and_trajectory_bounds',
              12 * n ** 4 * eta / (1 - 12 * n ** 4 * eta)
              < Fraction(24, n ** 116))

    # Independent two-history finite probability check of the exact
    # three-contraction identity; the finite weight deliberately has
    # both signs. The actual prescribed character kernel is positive.
    p = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 2))
    w = (Fraction(1, 4), Fraction(2, 3), Fraction(1, 2))
    wj = (Fraction(-1, 5), Fraction(3, 7), Fraction(2, 5))
    direct = sum((p[i] * p[j] * (w[i] * w[j] - wj[i] * wj[j]) ** 2
                  for i in range(3) for j in range(3)), Fraction(0))
    ww = sum((p[i] * w[i] ** 2 for i in range(3)), Fraction(0))
    jj = sum((p[i] * wj[i] ** 2 for i in range(3)), Fraction(0))
    wjmix = sum((p[i] * w[i] * wj[i] for i in range(3)), Fraction(0))
    check('product_and_trajectory_bounds', direct == ww ** 2 + jj ** 2 - 2 * wjmix ** 2)


def check_six_staple_remainder():
    vectors = [tuple(Fraction(i) for i in row) for row in
               ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1), (-1,0,0,0))]
    vectors.append(tuple(Fraction(i, 5) for i in (1, 2, 2, 4)))
    for v in vectors:
        check('compatible_six_staple_remainder', sum(x*x for x in v) == 1)
    x = [linear(v) for v in vectors]
    order = 6
    # Work with the complete six-star products. Their common e^-6beta
    # is inserted after constructing the finite Bessel coefficient series.
    full_without_scalar = exp_series(add(*x), order)
    finite_without_scalar = [{ZERO: Fraction(1)}] + [{} for _ in range(order)]
    for one_x in x:
        k = [{} for _ in range(order + 1)]
        for r in range(order // 2 + 1):
            k[2*r] = {ZERO: Fraction(1, 4 ** r * factorial(r) * factorial(r+1))}
            if 2*r+1 <= order:
                k[2*r+1] = scale(one_x, Fraction(2, 4 ** r * factorial(r) * factorial(r+2)))
        finite_without_scalar = series_mul(finite_without_scalar, k, order)
    exponential = [{ZERO: Fraction((-6) ** n, factorial(n))} for n in range(order+1)]
    full = series_mul(exponential, full_without_scalar, order)
    finite = series_mul(exponential, finite_without_scalar, order)
    residual = [add(a, scale(b, -1)) for a, b in zip(full, finite)]
    expected_leading = scale(add(*(add(scale(power(p, 2), 4), {ZERO: Fraction(-1)})
                                   for p in x)), Fraction(1, 8))
    check('compatible_six_staple_remainder', residual[0] == {})
    check('compatible_six_staple_remainder', residual[1] == {})
    check('compatible_six_staple_remainder', residual[2] == expected_leading)
    squared_direct = series_mul(residual, residual, order)

    # Independent three-term tensor route: radial exponential at 2v,
    # finite polynomial times radial exponential at v, and finite square
    # at zero staple. Here all integrations are exact quaternion moments.
    doubled = exp_series(scale(add(*x), 2), order)
    cross = series_mul(full_without_scalar, finite_without_scalar, order)
    finite_square = series_mul(finite_without_scalar, finite_without_scalar, order)
    three_term = [add(doubled[n], scale(cross[n], -2), finite_square[n])
                  for n in range(order+1)]
    exp_squared = [{ZERO: Fraction((-12) ** n, factorial(n))} for n in range(order+1)]
    squared_three = series_mul(exp_squared, three_term, order)

    q0 = linear((Fraction(1), Fraction(0), Fraction(0), Fraction(0)))
    q1 = linear((Fraction(0), Fraction(1), Fraction(0), Fraction(0)))
    q2 = linear((Fraction(0), Fraction(0), Fraction(1), Fraction(0)))
    q3 = linear((Fraction(0), Fraction(0), Fraction(0), Fraction(1)))
    auxiliary_source = add(q0, scale(mul(q1, q2), 2), scale(power(q3, 2), -3))
    source_square = power(auxiliary_source, 2)
    bare = []
    sourced = []
    for n in range(order+1):
        check('compatible_six_staple_remainder', squared_direct[n] == squared_three[n])
        a = haar(squared_direct[n])
        b = haar(squared_three[n])
        check('compatible_six_staple_remainder', a == b)
        aa = haar(mul(squared_direct[n], source_square))
        bb = haar(mul(squared_three[n], source_square))
        check('compatible_six_staple_remainder', aa == bb)
        bare.append(str(a))
        sourced.append(str(aa))

    # Spin-one character orthogonality is an independent expression
    # for the leading scalar coefficient, with signed cross terms kept.
    character_pairs = [Fraction(4 * sum(a*b for a,b in zip(v,u)) ** 2 - 1, 3)
                       for v in vectors for u in vectors]
    character_leading = sum(character_pairs, Fraction(0)) / 64
    check('compatible_six_staple_remainder', character_leading == Fraction(9, 400))
    check('compatible_six_staple_remainder', haar(squared_direct[4]) == character_leading)
    check('compatible_six_staple_remainder', any(a < 0 for a in character_pairs))
    return {
        'gauge_geometry': 'six incident plaquettes of one original selected temporal link',
        'boundary_assignment': 'surrounding spatial links are identity; six neighboring temporal links realize the listed rational staples',
        'staple_unit_vectors': [[str(a) for a in v] for v in vectors],
        'finite_character_label': 1,
        'series_coefficients_through_order': order,
        'squared_remainder_haar_coefficients': bare,
        'auxiliary_polynomial_source': 'q0 + 2 q1 q2 - 3 q3^2',
        'auxiliary_source_weighted_squared_remainder_coefficients': sourced,
        'leading_scalar_coefficient_independent_character_check': str(character_leading),
        'physical_source_used': False,
        'physical_endpoint_evidence': False,
    }


def run():
    manifest = check_inputs()
    check_geometry()
    check_product_and_trajectory()
    fixture = check_six_staple_remainder()
    return {
        'author': 'ChatGPT, GPT-6 Astra Pro, internal agent /root/contracted_tail_40',
        'input_pull_request': 229,
        'input_commit': manifest['input_commit'],
        'input_tree': manifest['input_tree'],
        'groups': dict(COUNTS),
        'group_count': len(COUNTS),
        'internal_assertions': sum(COUNTS.values()),
        'N36_exact_batch_counts': {
            'selected_temporal_links': 559872,
            'incident_plaquettes': 3359232,
            'remaining_plaquettes': 6718464,
        },
        'local_method_check': fixture,
        'uniform_bound_scope': 'Original beta_N=4 log N, all 3|N>=36 and original mass window; proof is in contracted_gauge_remainder.md.',
        'original_physical_current_centers_evaluated': 0,
        'original_physical_current_second_moments_evaluated': 0,
        'original_physical_signed_endpoints_evaluated': 0,
        'physical_response_determinant_excluded': False,
        'admissible_tuned_sequence_constructed': False,
        'score_increment_claimed': '0.00',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-certificate', action='store_true')
    args = parser.parse_args()
    result = run()
    encoded = json.dumps(result, indent=2) + '\n'
    if args.write_certificate:
        (HERE / 'contracted_gauge_remainder_certificate.json').write_text(encoded)
    print(encoded, end='')
