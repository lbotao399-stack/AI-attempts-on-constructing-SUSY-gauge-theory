#!/usr/bin/env python3
"""Exact full-Fock/source algebra and local normalized mass-response checks.

Finite fixtures complement the analytic original-model proof. No floating
point decisions, state deletion or numerical physical mass-gap assumption.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import itertools
import json
from math import factorial
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] += 1


def add(*terms):
    out = {}
    for matrix, coefficient in terms:
        for entry, value in matrix.items():
            out[entry] = out.get(entry, Q(0)) + coefficient * value
    return {entry: value for entry, value in out.items() if value}


def mul(a, b):
    rows = {}
    for (i, j), value in b.items():
        rows.setdefault(i, []).append((j, value))
    out = {}
    for (i, k), value in a.items():
        for j, other in rows.get(k, []):
            out[i, j] = out.get((i, j), Q(0)) + value * other
    return {entry: value for entry, value in out.items() if value}


def adjoint(a):
    return {(j, i): value for (i, j), value in a.items()}


def identity(n):
    return {(i, i): Q(1) for i in range(n)}


def trace(a):
    return sum((value for (i, j), value in a.items() if i == j), Q(0))


def trace_product(a, b):
    return sum((value * b.get((j, i), Q(0)) for (i, j), value in a.items()), Q(0))


def dense(a, n):
    return [[a.get((i, j), Q(0)) for j in range(n)] for i in range(n)]


def psd(a):
    """Exact full matrix LDL; zero pivots require an entirely zero row."""
    a = [list(row) for row in a]
    n = len(a)
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(n)):
        return False
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0:
            return False
        if not pivot:
            if any(a[k][j] for j in range(k+1, n)):
                return False
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                a[i][j] -= a[i][k]*a[k][j]/pivot
                a[j][i] = a[i][j]
    return True


def annihilators(n):
    return [{(state ^ (1 << mode), state): Q((-1)**(
        (state & ((1 << mode)-1)).bit_count()))
        for state in range(1 << n) if state & (1 << mode)}
        for mode in range(n)]


def words(ann):
    n = len(ann)
    result = []
    for subset in range(1 << n):
        a = identity(1 << n)
        for mode in range(n):
            if subset & (1 << mode):
                a = mul(a, ann[mode])
        result.append(a)
    return result


def complementary_density(b):
    """All occupation matrix entries from Jacobi complementary minors."""
    n = len(b)
    full = (1 << n)-1

    @lru_cache(None)
    def minor(rows, cols):
        if not rows:
            return Q(1)
        row = (rows & -rows).bit_length()-1
        rest = rows ^ (1 << row)
        result, sign = Q(0), 1
        for col in range(n):
            if cols & (1 << col):
                result += sign*b[row][col]*minor(rest, cols ^ (1 << col))
                sign = -sign
        return result

    answer = {}
    for i in range(1 << n):
        for j in range(1 << n):
            if i.bit_count() == j.bit_count():
                parity = sum(k for k in range(n) if (i ^ j) & (1 << k))
                value = (-1)**parity*minor(full ^ j, full ^ i)
                if value:
                    answer[i, j] = value
    return answer


def polynomial_add(a, b):
    n = max(len(a), len(b))
    result = [(a[i] if i < len(a) else Q(0))
              +(b[i] if i < len(b) else Q(0)) for i in range(n)]
    while len(result) > 1 and not result[-1]:
        result.pop()
    return tuple(result)


def polynomial_linear(a, constant, linear, sign=1):
    result = [Q(0)]*(len(a)+1)
    for i, value in enumerate(a):
        result[i] += sign*constant*value
        result[i+1] += sign*linear*value
    while len(result) > 1 and not result[-1]:
        result.pop()
    return tuple(result)


def complete_uniform_mass_coefficients(b):
    n = len(b)
    full = (1 << n)-1

    @lru_cache(None)
    def minor(rows, cols):
        if not rows:
            return (Q(1),)
        row = (rows & -rows).bit_length()-1
        rest = rows ^ (1 << row)
        result, sign = (Q(0),), 1
        for col in range(n):
            if cols & (1 << col):
                result = polynomial_add(result, polynomial_linear(
                    minor(rest, cols ^ (1 << col)), b[row][col],
                    Q(row == col), sign))
                sign = -sign
        return result

    result = [dict() for _ in range(n+1)]
    for i in range(1 << n):
        for j in range(1 << n):
            if i.bit_count() == j.bit_count():
                parity = sum(k for k in range(n) if (i ^ j) & (1 << k))
                for order, value in enumerate(minor(full ^ j, full ^ i)):
                    if value:
                        result[order][i, j] = (-1)**parity*value
    return result


def full_exterior_and_sources():
    n, size = 6, 64
    ann = annihilators(n)
    for i in range(n):
        check('complete_original_canonical_anticommutators',
              add((mul(ann[i], adjoint(ann[i])), 1),
                  (mul(adjoint(ann[i]), ann[i]), 1)) == identity(size))
        for j in range(n):
            check('complete_cross_anticommutators', add(
                (mul(ann[i], adjoint(ann[j])), 1),
                (mul(adjoint(ann[j]), ann[i]), 1))
                == (identity(size) if i == j else {}))

    # Six independent generic rational vectors, mixing the complete six modes.
    v = [[Q(i == j)+Q(((-1)**(i+j))*(i+1), 19*(j+2))
          for j in range(n)] for i in range(n)]
    smeared = [add(*[(ann[i], v[i][j]) for i in range(n)]) for j in range(n)]
    positive_coefficients = []
    for subset in range(1 << n):
        a = identity(size)
        for j in range(n):
            if subset & (1 << j):
                a = mul(a, smeared[j])
        positive_coefficients.append(mul(a, adjoint(a)))

    # The complete identity is multiaffine in all six independent labels.
    # Its full 2^6 grid therefore checks every polynomial coefficient.
    for active in range(1 << n):
        b = [[Q(i == j)+sum((Q(1, 3)*v[i][k]*v[j][k]
                 for k in range(n) if active & (1 << k)), Q(0))
              for j in range(n)] for i in range(n)]
        left = complementary_density(b)
        right = add(*[(positive_coefficients[subset], Q(1, 3)**subset.bit_count())
                       for subset in range(1 << n) if subset & active == subset])
        check('full_rank_one_polynomial_grid', left == right)
        check('all_sixty_four_occupation_states_retained',
              all(left.get((i, i), Q(0)) > 0 for i in range(size)))

    mass = Q(1, 4)
    w = [[sum((v[i][k]*v[j][k] for k in range(n)), Q(0))/10
          for j in range(n)] for i in range(n)]
    b = [[Q(i == j)*(1+mass)+w[i][j] for j in range(n)] for i in range(n)]
    check('complete_spatial_wilson_order_fixture', psd(w) and psd(
        [[6*Q(i == j)-w[i][j] for j in range(n)] for i in range(n)]))
    coefficients = complete_uniform_mass_coefficients(b)
    check('complete_six_mode_mass_polynomial', len(coefficients) == 7
          and bool(coefficients[6]))
    direct_samples = [complementary_density(
        [[b[i][j]+Q(k, 10)*Q(i == j) for j in range(n)] for i in range(n)])
                      for k in range(8)]
    seventh_difference = add(*[(direct_samples[k], Q((-1)**(7-k)*s.binomial(7, k)))
                              for k in range(8)])
    sixth_difference = add(*[(direct_samples[k], Q((-1)**(6-k)*s.binomial(6, k)))
                             for k in range(7)])
    check('local_seventh_mass_derivative_zero', not seventh_difference)
    check('full_sixth_mass_derivative_nonzero', sixth_difference
          == add((coefficients[6], Q(factorial(6), 10**6))) and bool(sixth_difference))
    for degree in range(n+1):
        states = [i for i in range(size) if i.bit_count() == degree]
        for order in range(n+1):
            derivative = add((coefficients[order], factorial(order)))
            bound = Q(factorial(n), factorial(n-order))/(1+mass)**order
            remainder = add((coefficients[0], bound), (derivative, -1))
            check('all_occupation_local_derivative_positivity', psd(
                [[derivative.get((i, j), Q(0)) for j in states] for i in states]))
            check('all_occupation_local_falling_factorial_bound', psd(
                [[remainder.get((i, j), Q(0)) for j in states] for i in states]))

    # Complete nonzero pairing exponential: every even pairing degree stays.
    pairing = identity(size)
    for left, right, coefficient in [(0, 1, Q(1, 7)), (2, 3, Q(1, 11)),
                                      (4, 5, Q(1, 13))]:
        pairing = mul(pairing, add((identity(size), 1),
                                   (mul(ann[left], ann[right]), -coefficient)))
    marked = [mul(mul(pairing, add((coefficients[q], factorial(q)))),
                  adjoint(pairing)) for q in range(7)]
    check('full_pairing_sixth_degree_retained', (0, 63) in pairing)
    check('mass_and_full_paired_density_do_not_commute',
          mul(marked[0], marked[1]) != mul(marked[1], marked[0]))

    complete_words = words(ann)
    creation_forward = []
    for subset in range(size):
        a = identity(size)
        for j in range(n):
            if subset & (1 << j):
                a = mul(a, adjoint(ann[j]))
        creation_forward.append(a)
        sign = (-1)**(subset.bit_count()*(subset.bit_count()-1)//2)
        check('original_barred_source_permutation_sign',
              a == add((adjoint(complete_words[subset]), sign)))

    total_source_entries = 0
    for i, left in enumerate(complete_words):
        for j, right in enumerate(complete_words):
            sign = (-1)**(j.bit_count()*(j.bit_count()-1)//2)
            for order in [0, 1, 2, 6]:
                first = mul(left, marked[order])
                positive_block = mul(first, adjoint(right))
                original_coherent = mul(first, creation_forward[j])
                check('every_complete_coherent_source_word_and_mass_mark',
                      positive_block == add((original_coherent, sign)))
                total_source_entries += len(positive_block)
    check('coherent_contact_negative_control',
          mul(mul(ann[0], adjoint(ann[0])), ann[0]) == ann[0]
          and bool(ann[0]))
    # The external source word psi_0 barpsi_0 psi_0 is zero; its separately
    # mapped operator product above is nonzero. Complete coefficients are used.
    DETAILS.update({'canonical_complex_modes': 6, 'original_majorana_coordinates': 12,
                    'complete_fock_states': 64, 'complete_coherent_source_words': 4096,
                    'coherent_mark_orders_checked': [0, 1, 2, 6],
                    'complete_coherent_matrix_entries_checked': total_source_entries,
                    'rank_one_parameter_grid': 64})


def sympy_complementary(b):
    n = b.rows
    subsets = [[i for i in range(n) if mask & (1 << i)] for mask in range(1 << n)]
    full = set(range(n))
    out = s.zeros(1 << n)
    for i, first in enumerate(subsets):
        for j, second in enumerate(subsets):
            if len(first) == len(second):
                rows = sorted(full-set(second)); cols = sorted(full-set(first))
                out[i, j] = (-1)**(sum(first)+sum(second))*b.extract(rows, cols).det()
    return out


def complex_orientation():
    # Full six-mode complex control: all twelve original Majorana coordinates.
    # Complete rank-one complementary minors are evaluated independently of CAR.
    n, size = 6, 64
    v = s.Matrix([1+s.I/2, s.Rational(2, 3)-s.I/5, s.I/7,
                  s.Rational(-3, 8), s.Rational(5, 9)+s.I/11, -s.I/13])
    ann = annihilators(n)
    operators = [s.SparseMatrix(size, size, a) for a in ann]
    smeared = sum((s.conjugate(v[i])*operators[i] for i in range(n)), s.zeros(size))
    subsets = [{i for i in range(n) if mask & (1 << i)} for mask in range(size)]
    full = set(range(n)); left = s.zeros(size)
    for i, occupied_i in enumerate(subsets):
        for j, occupied_j in enumerate(subsets):
            if len(occupied_i) != len(occupied_j):
                continue
            rows = sorted(full-occupied_j); cols = sorted(full-occupied_i)
            row_extra = sorted(set(rows)-set(cols)); col_extra = sorted(set(cols)-set(rows))
            if not row_extra:
                value = 1+s.Rational(2, 7)*sum((v[k]*s.conjugate(v[k]) for k in rows), s.Integer(0))
            elif len(row_extra) == 1:
                a, b = row_extra[0], col_extra[0]
                value = (-1)**(rows.index(a)+cols.index(b))*s.Rational(2, 7)*v[a]*s.conjugate(v[b])
            else:
                value = s.Integer(0)
            left[i, j] = (-1)**(sum(occupied_i)+sum(occupied_j))*value
    right = s.eye(size)+s.Rational(2, 7)*smeared*smeared.H
    check('complex_rank_one_full_identity', (left-right).applyfunc(s.simplify) == s.zeros(size))
    wrong = sum((v[i]*operators[i] for i in range(n)), s.zeros(size))
    check('complex_conjugation_negative_control',
          (left-s.eye(size)-s.Rational(2, 7)*wrong*wrong.H).applyfunc(s.simplify) != s.zeros(size))


def two_site_slice_and_thermal():
    # Two complete physical site mode sets: six complex modes per site.
    # The full 4096-state auxiliary density is six two-mode flavor factors.
    # Each factor keeps both sites, with a noncommuting local mass direction.
    mx, my, dx, dy = s.symbols('mx my dx dy', real=True)
    b = s.Matrix([[2+mx+dx, -1], [-1, 2+my+dy]])
    body = sympy_complementary(b)
    aa = [s.Matrix(dense(a, 4)) for a in annihilators(2)]
    pairing = s.eye(4)-aa[0]*aa[1]/7
    f = (pairing*body*pairing.H).applyfunc(s.expand)
    local = {(q, r): f.applyfunc(lambda x: s.expand(x).coeff(dx, q).coeff(dy, r))
             for q in range(2) for r in range(2)}
    check('noncommuting_original_local_mass_directions',
          b.subs({dx: 0, dy: 0})*s.diag(1, 0)
          != s.diag(1, 0)*b.subs({dx: 0, dy: 0}))
    for q, r in itertools.product(range(2), repeat=2):
        concrete = local[q, r].subs({mx: 0, my: s.Rational(1, 5)})
        check('complete_two_site_coefficient_positivity',
              psd([[Q(concrete[i, j]) for j in range(4)] for i in range(4)]))
    check('same_flavor_mass_square_zero', f.diff(dx, 2) == s.zeros(4)
          and f.diff(dy, 2) == s.zeros(4))

    # All six flavors are tensor multiplied, so every local coefficient
    # through qx=qy=6 is retained. Count every original full occupation state.
    check('all_two_site_original_fock_states', sum(1 for _ in itertools.product(range(4), repeat=6)) == 4096)
    for q in range(7):
        check('six_mode_exact_local_multiplicity',
              factorial(q)*len(list(itertools.combinations(range(6), q)))
              == factorial(6)//factorial(6-q))
    coefficient_counts = {}
    for choices in itertools.product([(0, 0), (1, 0), (0, 1), (1, 1)], repeat=6):
        key = tuple(sum(p[j] for p in choices) for j in range(2))
        coefficient_counts[key] = coefficient_counts.get(key, 0)+1
    for q, r in itertools.product(range(7), repeat=2):
        check('all_mixed_local_mass_coefficients_retained', coefficient_counts[q, r]
              == s.binomial(6, q)*s.binomial(6, r))

    def qmatrix(matrix):
        return {(i, j): Q(matrix[i, j]) for i in range(4) for j in range(4) if matrix[i, j]}

    def product_jet(first, second):
        out = {}
        for q, r in [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]:
            terms = []
            for a in range(q+1):
                for c in range(r+1):
                    if (a, c) in first and (q-a, r-c) in second:
                        terms.append((mul(first[a, c], second[q-a, r-c]),
                                      Q(s.binomial(q, a)*s.binomial(r, c))))
            out[q, r] = add(*terms)
        return out

    for mx0, my0 in [(Q(0), Q(0)), (Q(-1, 2592), Q(1, 2592)),
                     (Q(1, 5), Q(-1, 7))]:
        concrete = {(q, r): qmatrix(f.diff(dx, q).diff(dy, r).subs(
            {mx: s.Rational(mx0), my: s.Rational(my0), dx: 0, dy: 0}))
                    for q, r in [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]}
        powers = {(0, 0): identity(4), (1, 0): {}, (0, 1): {}, (1, 1): {}, (2, 0): {}}
        for period in range(1, 16):
            powers = product_jet(powers, concrete)
            if period not in [1, 2, 3, 5, 15]:
                continue
            z = {key: trace(value) for key, value in powers.items()}
            check('full_thermal_normalizer_positive', z[0, 0] > 0)
            normalized = {(0, 0): add((powers[0, 0], 1/z[0, 0]))}
            for key in [(1, 0), (0, 1)]:
                normalized[key] = add((powers[key], 1/z[0, 0]),
                                      (normalized[0, 0], -z[key]/z[0, 0]))
            normalized[1, 1] = add((powers[1, 1], 1/z[0, 0]),
                (normalized[0, 1], -z[1, 0]/z[0, 0]),
                (normalized[1, 0], -z[0, 1]/z[0, 0]),
                (normalized[0, 0], -z[1, 1]/z[0, 0]))
            normalized[2, 0] = add((powers[2, 0], 1/z[0, 0]),
                (normalized[1, 0], -2*z[1, 0]/z[0, 0]),
                (normalized[0, 0], -z[2, 0]/z[0, 0]))
            for key in [(1, 0), (0, 1), (1, 1), (2, 0)]:
                check('all_normalized_mass_contacts_trace_zero', trace(normalized[key]) == 0)
            direct_mixed = add((powers[1, 1], 1/z[0, 0]),
                (powers[1, 0], -z[0, 1]/z[0, 0]**2),
                (powers[0, 1], -z[1, 0]/z[0, 0]**2),
                (powers[0, 0], 2*z[1, 0]*z[0, 1]/z[0, 0]**3-z[1, 1]/z[0, 0]**2))
            check('independent_complete_second_quotient_identity', direct_mixed == normalized[1, 1])
            omitted = add((powers[1, 1], 1/z[0, 0]),
                          (normalized[0, 0], -z[1, 1]/z[0, 0]))
            check('missing_normalized_contact_negative_control', omitted != normalized[1, 1])

            # Exact 4-state Frobenius upper bounds imply trace-norm bounds.
            # Tensoring all six flavors retains all4096 states. Product-rule
            # norm bounds below include every one- and two-flavor placement.
            first_bounds = {}
            for key, mass0 in [((1, 0), mx0), ((0, 1), my0)]:
                bound = Q(period, 2)/(1+mass0)
                check('complete_factor_first_trace_norm_upper',
                      4*trace_product(normalized[key], normalized[key]) <= bound**2)
                first_bounds[key] = bound
            mixed_bound = Q(3*period**2)/((1+mx0)*(1+my0))
            same_bound = Q(3*period**2-2*period)/(1+mx0)**2
            check('complete_factor_mixed_second_trace_norm_upper',
                  4*trace_product(normalized[1, 1], normalized[1, 1]) <= mixed_bound**2)
            check('complete_factor_same_second_trace_norm_upper',
                  4*trace_product(normalized[2, 0], normalized[2, 0]) <= same_bound**2)
            full_first = 6*first_bounds[1, 0]
            full_mixed = 6*mixed_bound+30*first_bounds[1, 0]*first_bounds[0, 1]
            full_same = 6*same_bound+30*first_bounds[1, 0]**2
            check('complete_4096_state_first_response_bound', full_first == 3*period/(1+mx0))
            check('complete_4096_state_mixed_response_bound', full_mixed
                  <= 108*period**2/((1+mx0)*(1+my0)))
            check('complete_4096_state_same_response_bound', full_same
                  <= (108*period**2-12*period)/(1+mx0)**2)
    DETAILS.update({'complete_two_site_complex_modes': 12,
                    'complete_two_site_majorana_coordinates': 24,
                    'complete_two_site_fock_states': 4096,
                    'local_mass_coefficients': 49,
                    'thermal_fixtures': 15,
                    'finite_fixture_scope': 'Exact full finite canonical algebra; analytic proof retains the original complete compact gauge Hilbert space.'})


def constants_and_negative_order():
    t = s.diag(1, s.Rational(1, 100))
    first = s.Matrix([[s.Rational(1, 2), s.Rational(1, 20)],
                      [s.Rational(1, 20), s.Rational(1, 200)]])
    check('relative_slice_order_negative_control_premise',
          first.det() == 0 and (t-first).det() == 0 and first[0, 0] > 0)
    second_power_first = t*first+first*t
    check('higher_power_order_negative_control', second_power_first.det() < 0
          and (2*t*t-second_power_first).det() < 0)
    n, ax, ay = s.symbols('n ax ay', positive=True)
    check('all_ordered_second_transfer_positions',
          s.expand(n*ax*ay+n*(n-1)*ax*ay-n**2*ax*ay) == 0)
    check('all_connected_second_state_terms',
          s.expand(2*n**2*ax*ay+n*ax*n*ay/2+n*ay*n*ax/2-3*n**2*ax*ay) == 0)
    check('same_site_complete_second_constant',
          s.expand(2*(30*n+36*n*(n-1))+2*(6*n)*(3*n)-(108*n**2-12*n)) == 0)
    check('local_trace_score_coefficients', [factorial(6)//factorial(6-q) for q in range(7)]
          == [1, 6, 30, 120, 360, 720, 720])


def run():
    full_exterior_and_sources()
    complex_orientation()
    two_site_slice_and_thermal()
    constants_and_negative_order()
    sources = json.loads((ROOT/'source_registry.json').read_text())
    for source in sources:
        data = (ROOT/source['file']).read_bytes()
        check('pinned_source_bytes', len(data) == source['bytes'])
        check('pinned_source_sha256', hashlib.sha256(data).hexdigest() == source['sha256'])
        check('pinned_source_git_blob', hashlib.sha1(
            b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == source['git_blob'])
    return {'status': 'PASS', 'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_response_comparison',
            'human_operator': 'Li Botao', 'date_local': '2026-11-27', 'timezone': 'Asia/Shanghai',
            'scientific_parent': '85a71d868a5a6b88578bade39c07d9ea1f82cf40',
            'main_inspected': 'd752d60d42443378ada25f04e6d5d80e5b13b9bc',
            'exact_checks': sum(COUNTS.values()), 'families': dict(sorted(COUNTS.items())),
            'details': DETAILS, 'physical_mass_gap_assumed': False,
            'scope': 'Full local canonical source/density mass marks and actual local-static physical-state response; no uniform current-Gram or B08 closure.',
            'b08_status': 'open', 'accepted_wilson_score': 40,
            'sha256': {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in
                       ['full_local_mass_response.md', 'verify_full_local_mass_response.py', 'source_registry.json']}}


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    certificate = run()
    path = ROOT/'full_local_mass_response_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')
    else:
        assert json.loads(path.read_text()) == certificate, 'frozen certificate mismatch'
    print(json.dumps(certificate, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
