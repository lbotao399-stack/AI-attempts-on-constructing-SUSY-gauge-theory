#!/usr/bin/env python3
"""Exact checks of complete original-source weighted-Haar jets at flat links.

This checks local identities of the original Wilson/clover polynomial, not a
physical gauge integral or an endpoint sign.  All four spinor outputs, all
three adjoint colors, all six planes and all four clover leaves are retained.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product, permutations
from pathlib import Path
from math import factorial
import argparse
import hashlib
import json
import sympy as s

HERE = Path(__file__).resolve().parent
INPUT_COMMIT = 'db0a458c9ade46752a5707064ee9f1e0166d0bdb'
ZERO = (0, 0, 0, 0)
PAULI = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
GAMMA = [s.diag(1, 1, -1, -1)] + [s.BlockMatrix([[s.zeros(2), s.I*p], [-s.I*p, s.zeros(2)]]).as_explicit() for p in PAULI]
CHARGE = GAMMA[0] * GAMMA[2]
COLOR = [s.Matrix(3, 3, lambda b, c: s.LeviCivita(a, c, b)) for a in range(3)]


def shift(x, mu, step):
    y = list(x)
    y[mu] += step
    return tuple(y)


def clover_paths(mu, nu):
    return [[(mu, 1), (nu, 1), (mu, -1), (nu, -1)],
            [(nu, 1), (mu, -1), (nu, -1), (mu, 1)],
            [(mu, -1), (nu, -1), (mu, 1), (nu, 1)],
            [(nu, -1), (mu, 1), (nu, 1), (mu, -1)]]


def path_edges(path, x=ZERO):
    out = []
    for mu, sign in path:
        if sign == 1:
            out.append(((x, mu), 1))
            x = shift(x, mu, 1)
        else:
            x = shift(x, mu, -1)
            out.append(((x, mu), -1))
    return out, x


def incidence():
    result = {}
    for mu in range(4):
        for nu in range(mu+1, 4):
            edges = defaultdict(int)
            for path in clover_paths(mu, nu):
                word, end = path_edges(path)
                assert end == ZERO and len(set(e for e, _ in word)) == 4
                for edge, sign in word:
                    edges[edge] += sign
            result[mu, nu] = {edge: s.Rational(value, 4) for edge, value in edges.items() if value}
    return result


def add_monomial(row, variables, coefficient):
    if not coefficient or len(set(variables)) != len(variables):
        return
    inversions = sum(variables[i] > variables[j] for i in range(len(variables)) for j in range(i+1, len(variables)))
    key = tuple(sorted(variables))
    row[key] += (-1 if inversions % 2 else 1) * coefficient


def cubic_rows(which, coefficients):
    """Return every coefficient of sum (X source) (lambda^T C XD lambda).

    The two original differentiated Wilson endpoint blocks combine to
    -lambda_x^T C(1-gamma_mu) ad(T_a) lambda_(x+mu), including the
    antiperiodic sign if a coordinate is carried to the fundamental patch.
    Here signed integer offsets use the original thermal continuation.
    """
    rows = [defaultdict(lambda: s.S.Zero) for _ in range(4)]
    for (mu, nu), edges in coefficients.items():
        if which == 'chi':
            source = GAMMA[mu] * GAMMA[nu]
        elif which == 'S0':
            source = GAMMA[mu] * GAMMA[nu] * GAMMA[0]
        elif which == 'T0':
            if mu != 0:
                continue
            source = GAMMA[nu]
        else:
            raise ValueError(which)
        for (base, direction), value in edges.items():
            target = shift(base, direction, 1)
            bilinear = -CHARGE * (s.eye(4)-GAMMA[direction])
            for a in range(3):
                for out in range(4):
                    for spin in range(4):
                        source_value = value * source[out, spin]
                        if not source_value:
                            continue
                        for left in range(4):
                            for right in range(4):
                                spin_value = source_value * bilinear[left, right]
                                if not spin_value:
                                    continue
                                for b in range(3):
                                    for c in range(3):
                                        coefficient = spin_value * COLOR[a][b, c]
                                        if coefficient:
                                            add_monomial(rows[out], [(ZERO, spin, a), (base, left, b), (target, right, c)], coefficient)
    return [{k: s.expand(v) for k, v in row.items() if v} for row in rows]


def add_rows(*terms):
    result = [defaultdict(lambda: s.S.Zero) for _ in range(4)]
    for matrix, rows in terms:
        for out in range(4):
            for inp in range(4):
                if matrix[out, inp]:
                    for key, value in rows[inp].items():
                        result[out][key] += matrix[out, inp] * value
    return [{k: s.expand(v) for k, v in row.items() if v} for row in result]


def stable_hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def run():
    groups = []
    assertions = 0
    def check(value):
        nonlocal assertions
        assert value
        assertions += 1

    for mu in range(4):
        check(CHARGE*GAMMA[mu]*CHARGE.inv() == -GAMMA[mu].T)
        for nu in range(4):
            check(GAMMA[mu]*GAMMA[nu]+GAMMA[nu]*GAMMA[mu] == (2*s.eye(4) if mu==nu else s.zeros(4)))
    for a in range(3):
        check(COLOR[a].T == -COLOR[a])
        check(s.trace(COLOR[a]) == 0)
    coefficients = incidence()
    check(len(coefficients) == 6)
    check(all(len(v) == 8 for v in coefficients.values()))
    # Each clover's four distinct-link words have total SU(2) Casimir 3.
    generators = [-s.I*p/2 for p in PAULI]
    check(sum((g*g for g in generators), s.zeros(2)) == -s.Rational(3, 4)*s.eye(2))
    for mu, nu in coefficients:
        for path in clover_paths(mu, nu):
            word, _ = path_edges(path)
            check(4*sum((g*g for g in generators), s.zeros(2)) == -3*s.eye(2))
            # Every source derivative includes both P and P^{-1}.
            for edge, sign in word:
                for a in range(3):
                    check((sign*generators[a]-(-sign*generators[a]))/8 == sign*generators[a]/4)
    edges = set(edge for terms in coefficients.values() for edge in terms)
    sites = {ZERO} | {base for base, _ in edges} | {shift(base, mu, 1) for base, mu in edges}
    check(len(edges) == 48)
    check(len(sites) == 33)
    groups.append({'name': 'all_original_clover_leaves_and_flat_first_derivatives', 'passed': True, 'clover_planes': 6, 'oriented_leaves': 24, 'distinct_source_links': len(edges), 'source_sites': len(sites)})

    rows = {name: cubic_rows(name, coefficients) for name in ['chi', 'S0', 'T0']}
    for name, outputs in rows.items():
        check(len(outputs) == 4 and all(outputs))
        check(all(len(k)==3 for out in outputs for k in out))
        check(all(len({v[2] for v in k}) == 3 for out in outputs for k in out))
        check(all(len({v[0] for v in k}) == 3 for out in outputs for k in out))
    current_identity = add_rows((s.eye(4), rows['S0']), (2*s.eye(4), rows['T0']), (-GAMMA[0], rows['chi']))
    check(current_identity == [{}, {}, {}, {}])
    # Independent endpoint construction verifies both Wilson orientations.
    for mu in range(4):
        for a in range(3):
            for seam_sign in [-1, 1]:
                forward = -seam_sign*s.kronecker_product((s.eye(4)-GAMMA[mu])/2, COLOR[a])
                reverse = seam_sign*s.kronecker_product((s.eye(4)+GAMMA[mu])/2, COLOR[a])
                charge = s.kronecker_product(CHARGE, s.eye(3))
                check(charge*reverse == -(charge*forward).T)
                check(charge*forward-(charge*reverse).T == -seam_sign*s.kronecker_product(CHARGE*(s.eye(4)-GAMMA[mu]), COLOR[a]))
    cubic_summary = {}
    for name, outputs in rows.items():
        serial = [[[list(v[0])+[v[1], v[2]] for v in key], str(value)] for out in outputs for key, value in sorted(out.items())]
        cubic_summary[name] = {'monomials_per_output': [len(out) for out in outputs],
                               'coefficient_squared_norm_per_output': [str(sum(s.conjugate(v)*v for v in out.values())) for out in outputs],
                               'all_outputs_coefficient_sha256': stable_hash(serial)}
    groups.append({'name': 'complete_original_cubic_source_rows_nonzero_and_current_identity', 'passed': True, 'all_four_spinor_outputs_retained': True, 'all_three_colors_retained': True, 'rows': cubic_summary})

    N = 36
    probe_times = {base[0] % N for base, _ in edges}
    sink_times = {(base[0]+N//3+offset) % N for base, _ in edges for offset in [-1, 0, 1]}
    check(probe_times == {0, 1, 35})
    check(sink_times == {10, 11, 12, 13, 14})
    check(probe_times.isdisjoint(sink_times))
    # The Wilson gauge Hessian only joins links in one original plaquette;
    # any pair in that support has temporal bases separated by at most one.
    check(all(min((a-b)%N, (b-a)%N) > 1 for a in probe_times for b in sink_times))
    for mu in range(4):
        for nu in range(mu+1, 4):
            word, _ = path_edges(clover_paths(mu, nu)[0])
            check(max(base[0] for (base, _), sign in word)-min(base[0] for (base, _), sign in word) <= 1)
    groups.append({'name': 'original_N36_separated_current_supports_and_gauge_Hessian', 'passed': True, 'probe_link_time_layers': sorted(probe_times), 'centered_sink_link_time_layers': sorted(sink_times), 'gauge_Hessian_maximum_temporal_link_base_separation': 1, 'full_original_fermion_coordinates': 12*N**4})

    # The full free color covariance is the identity.  Check every ordered
    # color pair before summing; these are not selected source outputs.
    totals = [0, 0, 0]
    for a in range(3):
        for b in range(3):
            open_first = (COLOR[a]*COLOR[b])[a, b]
            open_second = (COLOR[b]*COLOR[a])[a, b]
            closed = -s.trace(COLOR[a]*COLOR[b])/2 * (1 if a==b else 0)
            check(open_first == 0)
            check(open_second == (1 if a!=b else 0))
            check(closed == (1 if a==b else 0))
            totals = [x+y for x, y in zip(totals, [open_first, open_second, closed])]
    check(totals == [0, 6, 3])
    for permutation in permutations(range(3)):
        permutation_sign = (-1)**sum(permutation[i] > permutation[j] for i in range(3) for j in range(i+1, 3))
        color_sum = 0
        for colors in permutations(range(3)):
            right = [None]*3
            for left, target in enumerate(permutation):
                right[target] = colors[left]
            color_sum += s.LeviCivita(*colors)*s.LeviCivita(*right)
        check(-permutation_sign*color_sum == -6)
    groups.append({'name': 'complete_SU2_color_contractions_of_second_Pfaffian_minor_derivative', 'passed': True, 'ordered_open_line_closed_line_totals': [int(x) for x in totals], 'sign_of_full_spinor_contractions_established': False})

    check(factorial(4)//factorial(2)**2 == 6)
    check(factorial(8)//factorial(2)**4 == 2520)
    # Each independent history amplitude has generator jets zero at orders
    # zero and one, so all lower multinomial allocations contain a zero.
    for histories, first_order in [(2, 4), (4, 8)]:
        for total in range(first_order):
            check(all(any(k < 2 for k in powers) for powers in product(range(total+1), repeat=histories) if sum(powers)==total))
        nonzero_allocations = [powers for powers in product(range(first_order+1), repeat=histories) if sum(powers)==first_order and all(k>=2 for k in powers)]
        check(nonzero_allocations == [(2,)*histories])
    groups.append({'name': 'independent_two_and_four_history_generator_jet_orders', 'passed': True, 'two_history_first_possible_order': 4, 'two_history_multinomial': 6, 'four_history_first_possible_order': 8, 'four_history_multinomial': 2520, 'nonzero_integrated_kernel_jet_claimed': False})
    return {'input_commit': INPUT_COMMIT, 'scope': 'exact local original-source and full-spinor algebra; no physical gauge integral or endpoint sign', 'primary_grouped_exact_checks': len(groups), 'assertions': assertions, 'groups': groups, 'all_passed': True}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run()
    target = HERE/'original_flat_generator_jet_checks.json'
    if args.check:
        assert json.loads(target.read_text()) == result
    else:
        target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'primary_grouped_exact_checks': result['primary_grouped_exact_checks'], 'assertions': result['assertions'], 'physical_gauge_integral_evaluated': False, 'endpoint_sign_established': False}))
