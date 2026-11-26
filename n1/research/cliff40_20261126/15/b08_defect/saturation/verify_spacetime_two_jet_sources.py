#!/usr/bin/env python3
"""Exact full-field checks for the spacetime/two-jet/cubic-source supplier.

Finite tests corroborate the written all-period proof. They neither
integrate the interacting coarse law nor replace the full B0 by its
identity-source cubic evaluation.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import hashlib
import json
from math import factorial, lcm
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}


def check(value, family):
    if not bool(value):
        raise AssertionError(family)
    COUNTS[family] += 1


def zero(value, family):
    check(s.cancel(s.expand(value)) == 0, family)


def matrix_zero(matrix, family):
    check(all(s.cancel(s.expand(v)) == 0 for v in matrix), family)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


PAULI = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
EPSILON = s.Matrix([[0, 1], [-1, 0]])
CHARGE = s.zeros(2).row_join(EPSILON).col_join(EPSILON.row_join(s.zeros(2)))
GAMMA = [s.diag(1, 1, -1, -1)]
GAMMA += [s.zeros(2).row_join(s.I*p).col_join((-s.I*p).row_join(s.zeros(2)))
          for p in PAULI]
ADJOINT = [s.Matrix(3, 3, lambda b, c: s.LeviCivita(a, c, b)) for a in range(3)]
IDENTITY = s.eye(4)


def sources():
    records = json.loads((ROOT/'source_registry.json').read_text())
    for record in records:
        data = (ROOT/record['file']).read_bytes()
        check(len(data) == record['bytes'], 'source_bytes')
        check(hashlib.sha256(data).hexdigest() == record['sha256'], 'source_sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == record['git_blob'], 'source_git_blob')
        check(record['ref'] == '49e9dd7a2ae46c0b26485fc66c6e12b85be8a299',
              'published_input_revision')
    DETAILS['pinned_sources'] = len(records)


def clifford_dispersion_prices():
    for mu, nu in product(range(4), repeat=2):
        matrix_zero(GAMMA[mu]*GAMMA[nu]+GAMMA[nu]*GAMMA[mu]
                    -2*int(mu == nu)*IDENTITY, 'full_clifford')
    matrix_zero(CHARGE.T+CHARGE, 'charge_skew')
    matrix_zero(CHARGE.H*CHARGE-IDENTITY, 'charge_unitary')
    for mu in range(4):
        matrix_zero(CHARGE*GAMMA[mu]+GAMMA[mu].T*CHARGE, 'charge_clifford')
        for sign in [-1, 1]:
            check(sum(s.Abs(v) for v in CHARGE*(IDENTITY+sign*GAMMA[mu]))
                  == (4 if mu == 0 else 8), 'full_cubic_spin_entry_price')
        for row in range(4):
            check(sum(s.Abs(GAMMA[mu][row, col]) for col in range(4)) == 1,
                  'all_original_gamma_rows')
    for a, b in product(range(3), repeat=2):
        generators = [-s.I*p/2 for p in PAULI]
        matrix_zero(generators[a]*generators[b]-generators[b]*generators[a]
                    -sum((s.LeviCivita(a, b, c)*generators[c] for c in range(3)),
                         s.zeros(2)), 'full_original_color_bracket')
    for matrix in ADJOINT:
        check(sum(s.Abs(v) for v in matrix) == 2, 'full_adjoint_entry_price')

    v = s.symbols('v0:3', real=True)
    mass = s.symbols('mass', real=True)
    w = sum(v)
    S2 = sum(x*(2-x) for x in v)
    b = 1+mass+w
    cf = (b*b+1+S2)/(2*b)
    zero(w*w+S2-2*w-2*sum(v[i]*v[j] for i, j in combinations(range(3), 2)),
         'complete_transverse_modulus')
    zero(2*b*(cf-1)-((mass+w)**2+S2), 'dispersion_gap_identity')
    zero(2*b*(cf-((1+mass)+1/(1+mass))/2)
         -(2+(1+mass)-1/(1+mass))*w
         -2*sum(v[i]*v[j] for i, j in combinations(range(3), 2)),
         'signed_mass_gap_identity')
    check(F(2591, 2592)/8 > F(1, 9), 'transverse_gap_constant')
    check(F(1)+F(1, 3)+F(1, 18) > F(4, 3), 'periodic_denominator_constant')
    check(15*2592 < 16*2591, 'coincident_full_thermal_price')
    check(8*18**3*8 == 2**9*3**6, 'full_spacetime_constant')
    check(2048*(2**9*3**6)**2 == 2**29*3**12, 'first_real_jet_constant')
    check(2*2048*1024*(2**9*3**6)**3 == 2**49*3**18,
          'second_real_jet_constant')
    check(81**2/F(81)/3 == 27, 'all_forest_endpoint_pairs')
    z = s.symbols('z', nonzero=True)
    laurent = s.expand((1+z+1/z)**2)
    alias_sum = sum(3*laurent.coeff(z, degree)*z**degree
                    for degree in range(-2, 3) if degree % 3 == 0)
    zero(alias_sum-9, 'complete_one_direction_forest_alias_sum')
    check(F(9**4, 81) == 81, 'all_eighty_one_forest_aliases')
    for retained_period in range(1, 13):
        for root_difference in range(retained_period):
            coarse_distance = min(root_difference, retained_period-root_difference)
            for left, right in product(range(3), repeat=2):
                displacement = (3*root_difference+left-right) % (3*retained_period)
                fine_distance = min(displacement, 3*retained_period-displacement)
                check(fine_distance >= max(0, 3*coarse_distance-2),
                      'every_forest_coordinate_endpoint_distance')
    for distance in range(1, 65):
        check(3*distance-2 >= distance, 'original_forest_distance')
    for power in [0, 1, 2]:
        if power == 0:
            price = 4**9*(2**9*3**6)**3
        elif power == 1:
            price = 4**8*3*(2**29*3**12)*(2**9*3**6)**2
        else:
            price = 4**7*(3*(2**49*3**18)*(2**9*3**6)**2
                           +6*(2**29*3**12)**2*(2**9*3**6))
        check(price == 2**(45+18*power)*3**(18+7*power),
              'complete_six_field_signal_constant')


def one_axis_images():
    fixtures = [
        # Original antiperiodic time, zero transverse momentum, signed cap.
        (6, 0, -1, s.Rational(2593, 2592), [0, 0, 0, 0],
         s.Rational(2592, 2593)),
        (6, 0, -1, s.Rational(2591, 2592), [0, 0, 0, 0],
         s.Rational(2591, 2592)),
        # Spatial direction; original transverse temporal momentum -pi/2.
        (6, 1, 1, s.Rational(2), [1, 0, 0, 0], (3-s.sqrt(5))/2),
    ]
    results = []
    for period, axis, boundary, b, sine, q in fixtures:
        cf, sf = (q+1/q)/2, (1/q-q)/2
        zero(cf-(b*b+1+sum(v*v for v in sine))/(2*b), 'actual_axis_dispersion')
        complementary = sum((v*g for v, g in zip(sine, GAMMA)), s.zeros(4))
        numerator = (b-cf)*IDENTITY+s.I*complementary
        matrix_zero(numerator.H*numerator-sf*sf*IDENTITY, 'full_axis_numerator')
        images = []
        for time in range(period):
            H = (q**time+boundary*q**(period-time))/(2*b*sf*(1-boundary*q**period))
            if time == 0:
                value = IDENTITY/(2*b)+H*numerator
            else:
                U = (q**time-boundary*q**(period-time))/(2*b*(1-boundary*q**period))
                value = U*GAMMA[axis]+H*numerator
            images.append(value.applyfunc(s.simplify))

        def image_at(time):
            winding, reduced = divmod(time, period)
            return boundary**(winding % 2)*images[reduced]

        for time in range(period):
            applied = (b*IDENTITY-s.I*complementary)*images[time]
            applied -= (IDENTITY-GAMMA[axis])*image_at(time+1)/2
            applied -= (IDENTITY+GAMMA[axis])*image_at(time-1)/2
            matrix_zero(s.kronecker_product(applied-(IDENTITY if time == 0 else s.zeros(4)),
                                           s.eye(3)), 'complete_12_coordinate_axis_inverse')
        # Every time appears in these complete boundary-respecting convolutions.
        first = [-sum((image_at(time-u)*images[u] for u in range(period)), s.zeros(4))
                 for time in range(period)]
        def first_at(time):
            winding, reduced = divmod(time, period)
            return boundary**(winding % 2)*first[reduced]
        second = [-2*sum((image_at(time-u)*first[u] for u in range(period)), s.zeros(4))
                  for time in range(period)]
        for order, kernels, prior in [(1, first, images), (2, second, first)]:
            def at(time):
                winding, reduced = divmod(time, period)
                return boundary**(winding % 2)*kernels[reduced]
            for time in range(period):
                applied = (b*IDENTITY-s.I*complementary)*kernels[time]
                applied -= (IDENTITY-GAMMA[axis])*at(time+1)/2
                applied -= (IDENTITY+GAMMA[axis])*at(time-1)/2
                matrix_zero(applied+order*prior[time], 'complete_axis_real_mass_jet')
        results.append({'period': period, 'axis': axis, 'boundary_sign': boundary,
                        'b': str(b), 'exp_negative_energy': str(q)})
    DETAILS['original_one_axis_fixtures'] = results


def complete_period_three_kernel():
    # Every Fourier mode and position of the original period-three torus.
    # cos(pi*n/3), sin(pi*n/3)/sqrt(3), all exact rational.
    cosine = [F(1), F(1, 2), F(-1, 2), F(-1), F(-1, 2), F(1, 2)]
    sine = [F(0), F(1, 2), F(1, 2), F(0), F(-1, 2), F(-1, 2)]
    modes = list(product([1, 3, 5], [0, 2, 4], [0, 2, 4], [0, 2, 4]))
    positions = list(product(range(3), repeat=4))
    kernels = [dict() for _ in range(3)]
    for position in positions:
        real = [[F(0) for _ in range(5)] for _ in range(3)]
        irrational = [[F(0) for _ in range(5)] for _ in range(3)]
        for momentum in modes:
            phase = sum(a*b for a, b in zip(momentum, position)) % 6
            w = sum(1-cosine[n] for n in momentum)
            S2 = 3*sum(sine[n]**2 for n in momentum)
            denominator = w*w+S2
            check(denominator > 0, 'every_actual_thermal_mode_retained')
            scalar = [w, w*w-S2, w**3-3*w*S2]
            vector = [F(1), 2*w, 3*w*w-S2]
            for order in range(3):
                factor = F((-1)**order*factorial(order), 81)/denominator**(order+1)
                real[order][0] += factor*scalar[order]*cosine[phase]
                irrational[order][0] += factor*scalar[order]*sine[phase]
                for axis in range(4):
                    real[order][axis+1] += factor*vector[order]*3*sine[momentum[axis]]*sine[phase]
                    irrational[order][axis+1] -= factor*vector[order]*sine[momentum[axis]]*cosine[phase]
        for order in range(3):
            check(all(v == 0 for v in irrational[order]), 'complete_fourier_reality_cancellation')
            values = [s.Rational(v.numerator, v.denominator) for v in real[order]]
            kernels[order][position] = values[0]*IDENTITY+sum(
                (values[axis+1]*GAMMA[axis] for axis in range(4)), s.zeros(4))

    def at(order, position):
        winding = position[0]//3
        return (-1)**(winding % 2)*kernels[order][tuple(v % 3 for v in position)]

    for position in positions:
        for order in range(3):
            applied = 4*kernels[order][position]
            for axis in range(4):
                forward, backward = list(position), list(position)
                forward[axis] += 1
                backward[axis] -= 1
                applied -= (IDENTITY-GAMMA[axis])*at(order, forward)/2
                applied -= (IDENTITY+GAMMA[axis])*at(order, backward)/2
            target = (IDENTITY if position == (0, 0, 0, 0) else s.zeros(4)) if order == 0 \
                else -order*kernels[order-1][position]
            matrix_zero(s.kronecker_product(applied-target, s.eye(3)),
                        'entire_torus_12_coordinate_inverse_and_jets')
            inverse_position = tuple(-v for v in position)
            matrix_zero((kernels[order][position]*CHARGE.inv()).T
                        +at(order, inverse_position)*CHARGE.inv(),
                        'entire_torus_majorana_orientation')
    DETAILS['complete_fourier_fixture'] = {
        'fine_period': 3, 'fine_modes': len(modes), 'fine_sites': len(positions),
        'full_majorana_coordinates': 12*len(positions),
        'mass_orders': [0, 1, 2],
        'scope': 'Complete finite algebra fixture; source-signal theorem uses N>=12.'}


def complete_torus_convolutions():
    result = []
    for period in [3, 4, 5, 6]:
        points = list(product(range(period), repeat=4))
        index = {p: i for i, p in enumerate(points)}
        distance = [max(min(v, period-v) for v in p) for p in points]
        common = lcm(*range(1, period//2+2))
        w2 = [(common//(1+d))**2 for d in distance]
        w3 = [(common//(1+d))**3 for d in distance]
        for endpoint in points:
            c33 = c23 = 0
            for z in points:
                difference = tuple((a-b) % period for a, b in zip(endpoint, z))
                zi, di = index[z], index[difference]
                c33 += w3[zi]*w3[di]
                c23 += w2[zi]*w3[di]
            d = distance[index[endpoint]]
            check(c33*(1+d)**2 <= 2048*common**6, 'all_site_complete_33_convolution')
            check(c23*(1+d) <= 1024*common**5, 'all_site_complete_23_convolution')
        result.append({'period': period, 'all_sites': len(points),
                        'all_pairs_per_convolution': len(points)**2})
    for k in range(1, 25):
        check((2*k+1)**4-(2*k-1)**4 == 64*k**3+16*k,
              'exact_four_dimensional_shell')
        check(64*k**3+16*k <= 80*k**3, 'shell_majorant')
    check(324+324+1280 < 2048 and 162+162+640 < 1024, 'three_region_constants')
    DETAILS['full_torus_convolution_fixtures'] = result


def cubic_polynomial(period, center, nonidentity=False):
    polynomials = [defaultdict(lambda: s.Integer(0)) for _ in range(4)]

    def coordinate(point, spin, color):
        sign = (-1)**((point[0]//period) % 2)
        reduced = tuple(v % period for v in point)
        linear = 0
        for v in reduced:
            linear = linear*period+v
        return 12*linear+3*spin+color, sign

    def add(alpha, fields, coefficient):
        ids = [v[0] for v in fields]
        if len(set(ids)) < 3 or coefficient == 0:
            return
        sign = (-1)**sum(ids[i] > ids[j] for i, j in combinations(range(3), 2))
        sign *= fields[0][1]*fields[1][1]*fields[2][1]
        polynomials[alpha][tuple(sorted(ids))] += sign*coefficient

    rotation = s.Matrix([[s.Rational(-7, 25), s.Rational(-24, 25), 0],
                         [s.Rational(24, 25), s.Rational(-7, 25), 0], [0, 0, 1]])
    for axis, a in product(range(4), range(3)):
        for direction in [-1, 1]:
            neighbor = list(center)
            neighbor[axis] += direction
            neighbor = tuple(neighbor)
            start, end = (center, neighbor) if direction == 1 else (neighbor, center)
            R = rotation if nonidentity and axis == 1 and direction == 1 else s.eye(3)
            blocks = [(start, end, -(IDENTITY-GAMMA[axis])/2, ADJOINT[a]*R),
                      (end, start, (IDENTITY+GAMMA[axis])/2, R.T*ADJOINT[a])]
            for left, right, spin, color in blocks:
                full = s.kronecker_product(CHARGE*spin, color)
                for alpha, external in product(range(4), repeat=2):
                    outer = GAMMA[axis][alpha, external]
                    if outer == 0:
                        continue
                    for i, j in product(range(12), repeat=2):
                        if full[i, j] != 0:
                            add(alpha, [coordinate(center, external, a),
                                        coordinate(left, i//3, i % 3),
                                        coordinate(right, j//3, j % 3)], outer*full[i, j])
    return [{monomial: s.expand(value) for monomial, value in p.items() if s.expand(value) != 0}
            for p in polynomials]


def pairings(items):
    if not items:
        yield []
        return
    for j in range(1, len(items)):
        for rest in pairings(items[1:j]+items[j+1:]):
            yield [(items[0], items[j])]+rest


def pfaffian(matrix):
    if matrix.rows == 0:
        return s.Integer(1)
    return sum(((-1)**(j+1)*matrix[0, j]
                *pfaffian(matrix.extract([i for i in range(1, matrix.rows) if i != j],
                                         [i for i in range(1, matrix.rows) if i != j]))
                for j in range(1, matrix.rows)), s.Integer(0))


def full_cubic_sources():
    records = []
    for period in [3, 6, 12]:
        for center_time in [0, period-1]:
            polynomials = cubic_polynomial(period, (center_time, 0, 0, 0))
            for alpha, poly in enumerate(polynomials):
                check(len(poly) == 273, 'every_original_cubic_monomial')
                check(sum(s.Abs(v) for v in poly.values()) == 336,
                      'every_original_cubic_row_norm')
                for monomial in poly:
                    colors = [i % 3 for i in monomial]
                    check(sorted(colors) == [0, 1, 2], 'complete_cubic_color_content')
                    for i, j in combinations(range(3), 2):
                        check(colors[i] != colors[j], 'every_internal_cubic_contraction_zero')
            check(sum(sum(s.Abs(v) for v in poly.values()) for poly in polynomials) == 1344,
                  'entire_four_spinor_cubic_price')
            records.append({'period': period, 'center_time': center_time,
                            'full_majorana_coordinates': 12*period**4,
                            'source_monomials_per_output_row': [len(p) for p in polynomials]})
    colors = [0, 1, 2, 0, 1, 2]
    all_pairings = list(pairings(list(range(6))))
    crossing = [p for p in all_pairings if all((i < 3) != (j < 3) for i, j in p)]
    surviving = [p for p in all_pairings if all(colors[i] == colors[j] for i, j in p)]
    check(len(all_pairings) == 15 and len(crossing) == 6 and len(surviving) == 1,
          'full_six_field_pairing_inventory')
    u = s.symbols('u0:3')
    matrix = s.zeros(6)
    for i in range(3):
        matrix[i, i+3], matrix[i+3, i] = u[i], -u[i]
    zero(pfaffian(matrix)+u[0]*u[1]*u[2], 'full_six_field_wick_sign')
    for linear_color in range(3):
        labels = [0, 1, 2, linear_color]
        matrix = s.zeros(4)
        for i, j in combinations(range(4), 2):
            if labels[i] == labels[j]:
                matrix[i, j] = s.Symbol(f'covariance_{i}_{j}')
                matrix[j, i] = -matrix[i, j]
        zero(pfaffian(matrix), 'all_linear_source_cubic_correlations_zero')

    # Original nonidentity outgoing adjoint row: a scope negative control.
    # Repeated colors invalidate the identity-specific cancellation argument.
    nonidentity = cubic_polynomial(3, (0, 0, 0, 0), nonidentity=True)
    repeated = sum(len({i % 3 for i in monomial}) < 3
                   for poly in nonidentity for monomial in poly)
    check(repeated > 0, 'nonidentity_original_source_scope_negative_control')
    beta = s.symbols('beta', positive=True)
    for order in range(5):
        zero(s.diff(beta**-2, beta, order)-(-1)**order*factorial(order+1)*beta**(-order-2),
             'original_cubic_beta_prefactor')
    DETAILS['complete_original_cubic_fixtures'] = records
    DETAILS['six_field_pairings'] = {'all': 15, 'all_crossing': 6, 'color_allowed': 1}
    DETAILS['nonidentity_repeated_color_monomials'] = repeated


def run():
    sources()
    clifford_dispersion_prices()
    one_axis_images()
    complete_period_three_kernel()
    complete_torus_convolutions()
    full_cubic_sources()
    return {'status': 'PASS', 'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_connected_saturation',
            'human_operator': 'Li Botao', 'accepted_wilson_score': 40, 'b08_status': 'open',
            'scope': 'Complete identity-reference spacetime kernels, first two real mass jets, and original identity-evaluated cubic source; no full interacting coarse defect bracket bound.',
            'checks': dict(COUNTS), 'exact_checks': sum(COUNTS.values()), 'details': DETAILS,
            'sha256': {name: digest(ROOT/name) for name in
                       ['spacetime_two_jet_sources.md', 'verify_spacetime_two_jet_sources.py',
                        'source_registry.json']}}


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run()
    path = ROOT/'spacetime_two_jet_sources_certificate.json'
    if args.write:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    else:
        if json.loads(path.read_text()) != result:
            raise AssertionError('frozen certificate differs')
    print(json.dumps({'status': result['status'], 'exact_checks': result['exact_checks'],
                      'sources': result['details']['pinned_sources'],
                      'six_field_pairings': result['details']['six_field_pairings']}, sort_keys=True))


if __name__ == '__main__':
    main()
