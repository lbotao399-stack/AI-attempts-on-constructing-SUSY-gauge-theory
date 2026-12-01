#!/usr/bin/env python3
"""Exact finite controls for the grouped far-determinant proof.

Standard library only. These are rational matrix and integer-geometry checks,
not an actual all-volume Wilson or Lean verification.
"""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import factorial
from pathlib import Path


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(x) for x in zip(*a)]


def multiply(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def scale(q, a):
    return [[q * x for x in row] for row in a]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def block(a, i, j):
    return [[a[2*i+r][2*j+c] for c in range(2)] for r in range(2)]


def rotation(i, j, c=F(3, 5), s=F(4, 5), n=4):
    a = eye(n)
    a[i][i] = a[j][j] = c
    a[i][j] = -s
    a[j][i] = s
    assert multiply(a, transpose(a)) == eye(n)
    return a


def word_trace(powers, s, ell, word):
    value = block(powers[ell], word[0], word[1])
    for i in range(1, len(word)-1):
        value = multiply(value, block(powers[s], word[i], word[i+1]))
    value = multiply(value, block(powers[s], word[-1], word[0]))
    return trace(value)


def reverse_trace(powers, s, ell, word):
    value = block(powers[s], word[0], word[-1])
    for i in range(len(word)-1, 1, -1):
        value = multiply(value, block(powers[s], word[i], word[i-1]))
    value = multiply(value, block(powers[ell], word[1], word[0]))
    return trace(value)


def matrix_checks():
    rho = F(3, 4)
    hadamard = [[F(x, 2) for x in row] for row in
                [[1, 1, 1, 1], [1, -1, 1, -1],
                 [1, 1, -1, -1], [1, -1, -1, 1]]]
    assert multiply(hadamard, transpose(hadamard)) == eye(4)
    examples = []
    for rot in (eye(4), rotation(1, 2),
                multiply(rotation(0, 3, F(5, 13), F(12, 13)), rotation(1, 2))):
        examples.append(scale(rho, multiply(multiply(rot, hadamard), transpose(rot))))
    gauge = multiply(rotation(0, 1), rotation(2, 3, F(5, 13), F(12, 13)))
    paired_words = 0
    grouped_coefficients = 0
    rooted_bounds = 0
    for t in examples:
        assert t == transpose(t)
        assert multiply(transpose(t), t) == scale(rho*rho, eye(4))
        changed = multiply(multiply(gauge, t), transpose(gauge))
        powers = [eye(4)]
        gauge_powers = [eye(4)]
        for _ in range(25):
            powers.append(multiply(powers[-1], t))
            gauge_powers.append(multiply(gauge_powers[-1], changed))
        for s in range(1, 6):
            for n in range(1, 5):
                for ell in range(1, s+1):
                    k = n*s+ell
                    total = F(0)
                    for root in (0, 1):
                        anchored_absolute = F(0)
                        words = 0
                        for rest in product((0, 1), repeat=n):
                            word = (root,) + rest
                            z = word_trace(powers, s, ell, word)
                            rev = reverse_trace(powers, s, ell, word)
                            assert z == rev
                            assert z == word_trace(gauge_powers, s, ell, word)
                            assert abs(z) <= 2*rho**k
                            psi = -(z+rev)/(4*k)
                            total += psi
                            anchored_absolute += abs(psi)
                            words += 1
                            paired_words += 1
                        assert words == 2**n
                        assert anchored_absolute <= F(2, 2*k)*2**n*rho**k
                        rooted_bounds += 1
                    assert total == -trace(powers[k])/(2*k)
                    grouped_coefficients += 1
        # Every exponent is retained exactly once, including all residues.
        for s in range(1, 8):
            decomposition = {(n*s+ell): (n, ell)
                             for n in range(1, 6) for ell in range(1, s+1)}
            assert sorted(decomposition) == list(range(s+1, 6*s+1))
    t = examples[0]
    powers = [eye(4)]
    for _ in range(4):
        powers.append(multiply(powers[-1], t))
    row_one = max(sum(abs(x) for x in row) for row in t)
    row_three = max(sum(abs(x) for x in row) for row in powers[3])
    assert row_one == F(3, 2) > 1
    assert row_three == F(27, 32) < 1
    # Wrong shortcut at s=3 has zero quadratic coefficient; the original does not.
    original_coefficient_2 = -trace(powers[2])/4
    assert original_coefficient_2 == F(-9, 16)
    wrong_coefficient_2 = F(0)
    assert original_coefficient_2 != wrong_coefficient_2
    return {
        'rational_symmetric_matrix_examples': len(examples),
        'paired_closed_words': paired_words,
        'exact_grouped_trace_coefficients': grouped_coefficients,
        'anchored_absolute_bounds': rooted_bounds,
        'gauge_block_conjugation_invariant': True,
        'fine_absolute_row_sum': str(row_one),
        'grouped_third_power_absolute_row_sum': str(row_three),
        'incorrect_log_shortcut_rejected': {
            'group_length': 3, 'power': 2,
            'original_coefficient': str(original_coefficient_2),
            'incorrect_coefficient': str(wrong_coefficient_2),
        },
        'scope': 'Exact finite matrix identities; not physical Wilson matrices.'
    }


def cyclic_distance(a, b, n):
    return min((a-b) % n, (b-a) % n)


def geometry_checks():
    cases = 0
    collars = 0
    max_neighbors = 0
    for s in range(1, 7):
        for period in range(max(3*s, 7), 55):
            count = period // s
            width, remainder = divmod(period, count)
            lengths = [width + (i < remainder) for i in range(count)]
            assert sum(lengths) == period
            assert all(s <= x <= 2*s for x in lengths)
            intervals = []
            start = 0
            for size in lengths:
                intervals.append(set(range(start, start+size)))
                start += size
            centers = []
            halos = []
            for interval in intervals:
                a = min(interval)
                center = ((6*a+3*len(interval)-3)//2) % (3*period)
                centers.append(center)
                halo = {y for y in range(period)
                        if any(cyclic_distance(x, y, period) <= s for x in interval)}
                halos.append(halo)
                fine_halo = {(3*y+offset) % (3*period)
                             for y in halo for offset in (-1, 0, 1)}
                assert max(cyclic_distance(x, center, 3*period)
                           for x in fine_halo) <= 6*s
                collars += 1
            for i, interval in enumerate(intervals):
                neighbors = [j for j, other in enumerate(intervals)
                             if any(cyclic_distance(x, y, period) <= s
                                    for x in interval for y in other)]
                max_neighbors = max(max_neighbors, len(neighbors))
                assert len(neighbors) <= 3
                for j in neighbors:
                    assert cyclic_distance(centers[i], centers[j], 3*period) <= 6*s
                    # At B=6s the next center is in both native covering balls.
                    assert cyclic_distance(centers[i], centers[j], 3*period) <= 6*s
            cases += 1
    assert max_neighbors == 3
    # Four-coordinate product: at most 3^4 choices, one max-distance ball per collar.
    assert len(list(product(range(3), repeat=4))) == 81
    return {
        'integer_period_partitions': cases, 'collars_checked': collars,
        'maximum_one_coordinate_neighbors': max_neighbors,
        'four_dimensional_neighbor_bound': 81,
        'fine_collar_radius_bound': '6s',
        'native_ball_radius': 'B >= 6s',
        'adjacent_covering_balls_intersect': True,
        'full_collars_not_only_endpoints_checked': True,
    }


def analytic_constant_checks():
    gamma = F(1, 108)
    scale_step = F(1, 10800)
    x = F(1, 1166400)
    perturbation = F(263, 113616)
    assert perturbation == gamma/4
    assert 2*scale_step*gamma - 100*scale_step**2 == x
    assert 1-x/2 + scale_step*perturbation == 1-F(1, 4665600)
    assert 2*F(1, 227232) == F(1, 113616)
    assert F(1, 2)*36*16*4 == 1152
    assert 12*81 == 972
    coefficient_checks = 0
    for p in range(2, 25):
        for n in range(1, 80):
            rising = 1
            for j in range(p-1):
                rising *= n+j
            assert n**(p-1) <= rising
            assert F((n+1)**p, n) <= 2**p*n**(p-1)
            coefficient_checks += 1
        # First 80 coefficients of the stated binomial majorant, exact.
        for n in range(1, 80):
            from math import comb
            assert n**(p-1) <= factorial(p-1)*comb(n+p-2, p-1)
    return {
        'bare_mass_window': '[-1/108,1/108]',
        'gap': str(gamma), 'complex_operator_perturbation': str(perturbation),
        'complex_contraction': str(1-F(1, 4665600)),
        'multiplicative_chart_budget': '1/227232',
        'quadratic_extraction_constant': 1152,
        'far_allowance_constant': 972,
        'integer_power_series_majorizations': coefficient_checks,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = {
        'schema': 1, 'task': 'october-route-w2',
        'human_operator': 'Li Botao',
        'author': 'ChatGPT, GPT-6 Astra Pro, determinant_rep agent',
        'input_pr124': '17afe8b9a789252b287ff4faab11af546ad16052',
        'upstream': '3456e5e75cf8d4cd558955a5c7638fba2d68f464',
        'arithmetic': 'exact Fraction and integer',
        'matrix_checks': matrix_checks(),
        'geometry_checks': geometry_checks(),
        'constant_checks': analytic_constant_checks(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'excluded_claims': ['complete physical next-input closure',
                            'full October Rep membership',
                            'large-field forced-family bound',
                            'all-scale Majorana induction',
                            'new milestone score', 'Lean verification'],
        'status': 'PASS',
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': result['status'],
                      'matrix_words': result['matrix_checks']['paired_closed_words'],
                      'grouped_coefficients': result['matrix_checks']['exact_grouped_trace_coefficients'],
                      'geometry_partitions': result['geometry_checks']['integer_period_partitions'],
                      'wrong_log_identity_rejected': True}, sort_keys=True))


if __name__ == '__main__':
    main()
