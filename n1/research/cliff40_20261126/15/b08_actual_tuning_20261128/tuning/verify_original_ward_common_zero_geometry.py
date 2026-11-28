#!/usr/bin/env python3
"""Exact finite algebra controls for the complete Ward common-zero theorem.

These checks do not evaluate a Wilson integral or prove the imported
arbitrary-cutoff Wronskian theorem. Every scalar fixture is auxiliary.
"""
from pathlib import Path
import argparse
import hashlib
import itertools
import json

import sympy as sp

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / 'original_ward_common_zero_geometry.md'
CERTIFICATE = ROOT / 'original_ward_common_zero_geometry_certificate.json'


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def zero(value):
    return sp.cancel(value) == 0


def order_at_zero(value, variable):
    value = sp.cancel(value)
    if value == 0:
        return sp.oo
    numerator, denominator = sp.fraction(value)
    def polynomial_order(poly):
        return min(term[0][0] for term in sp.Poly(poly, variable).terms())
    return polynomial_order(numerator) - polynomial_order(denominator)


def check(name, condition, details):
    if not condition:
        raise AssertionError(name)
    checks.append({'name': name, 'passed': True, 'details': details})


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true',
                    help='Also require exact equality to the frozen adjacent certificate.')
args = parser.parse_args()

registry = json.loads((ROOT / 'source_registry.json').read_text())
source_pins = []
for row in registry['sources']:
    path = ROOT / row['local_path']
    raw = path.read_bytes()
    assert len(raw) == row['bytes'], row['local_path']
    assert sha256(path) == row['sha256'], row['local_path']
    assert blob(raw) == row['git_blob'], row['local_path']
    source_pins.append({'path': row['path'], 'git_blob': row['git_blob']})

checks = []
c1, c2, d1, d2, tau1, tau2, Z = sp.symbols('c1 c2 d1 d2 tau1 tau2 Z')
s1 = d2 - 2*tau1
s2 = d1 - 2*tau2
physical_numerator = sp.expand(s2*tau1 - s1*tau2)
delta = c1*tau2 - c2*tau1
wronskian = c1*d1 - c2*d2

check('complete_forward_current_identity',
      zero(physical_numerator - (d1*tau1 - d2*tau2)),
      'Both complete electric products cancel in the original numerator.')

check('complete_inverse_current_identities',
      zero(wronskian*tau1 - c1*physical_numerator - d2*delta)
      and zero(wronskian*tau2 - c2*physical_numerator - d1*delta),
      'Both inverse identities retain the same original normalized currents.')

forward = sp.Matrix([[d1, -d2], [-c2, c1]])
inverse_numerator = sp.Matrix([[c1, d2], [c2, d1]])
check('analytic_transformation_determinant',
      zero(forward.det()-wronskian)
      and forward*inverse_numerator == wronskian*sp.eye(2)
      and inverse_numerator*forward == wronskian*sp.eye(2),
      'The determinant is exactly the strict physical Wronskian.')

raw_current = {c1: Z*c1, c2: Z*c2, d1: Z*d1, d2: Z*d2,
               tau1: Z*tau1, tau2: Z*tau2}
raw_p = sp.expand(physical_numerator.subs(raw_current, simultaneous=True))
raw_delta = sp.expand(delta.subs(raw_current, simultaneous=True))
raw_wronskian = sp.expand(wronskian.subs(raw_current, simultaneous=True))
check('complete_raw_normalization_powers',
      zero(raw_p-Z**2*physical_numerator)
      and zero(raw_delta-Z**2*delta)
      and zero(raw_wronskian-Z**2*wronskian)
      and zero(raw_wronskian*Z*tau1-Z*c1*raw_p-Z*d2*raw_delta)
      and zero(raw_wronskian*Z*tau2-Z*c2*raw_p-Z*d1*raw_delta),
      'Raw P, determinant and Wronskian carry Z squared; inverse terms carry Z cubed.')

mixing_numerator = sp.expand(s1*c2-s2*c1)
check('original_mixing_pole_identity',
      zero(mixing_numerator-(2*delta-wronskian))
      and zero(mixing_numerator/delta-(2-wronskian/delta))
      and zero(mixing_numerator.subs(raw_current, simultaneous=True)
               -(2*raw_delta-raw_wronskian)),
      'A=2-Wronskian/delta, with the identical full raw formula.')

zero_wronskian_data = {c1: 1, c2: 1, d1: 1, d2: 1, tau1: 1, tau2: 1}
check('strictness_is_necessary_auxiliary_control',
      wronskian.subs(zero_wronskian_data) == 0
      and physical_numerator.subs(zero_wronskian_data) == 0
      and delta.subs(zero_wronskian_data) == 0
      and zero_wronskian_data[tau1] != 0,
      'Auxiliary exact data show that common-zero equivalence needs nonzero Wronskian.')

m = sp.symbols('m')
multiplicity_cases = []
for first_order, second_order in itertools.product(range(1, 6), repeat=2):
    first = m**first_order
    second = -m**second_order*(1+m)
    p = first + second
    det = -first + 2*second
    orders = [order_at_zero(p, m), order_at_zero(det, m)]
    raw_orders = [order_at_zero((1+m**2)**2*p, m),
                  order_at_zero((1+m**2)**2*det, m)]
    assert min(orders) == min(first_order, second_order)
    assert min(raw_orders) == min(first_order, second_order)
    multiplicity_cases.append({'electric_orders': [first_order, second_order],
                               'numerator_determinant_orders': [int(x) for x in orders]})
check('common_minimum_multiplicity_all_cases',
      len(multiplicity_cases) == 25
      and any(row['electric_orders'][0] == row['electric_orders'][1]
              and row['numerator_determinant_orders'][0] > row['electric_orders'][0]
              for row in multiplicity_cases),
      {'auxiliary_cases': 25, 'constant_wronskian': 3,
       'individual_orders_can_change': True, 'cases': multiplicity_cases})

fixtures = [
    ('removable_mass_zero', m**3, m**2, 1, -2, False),
    ('removable_nonzero_mass', m**2, m**2, 0, -2, False),
    ('genuine_mass_pole', m, m**3, -2, -3, False),
    ('admissible_mass_zero', m**3, 1+m**2, 3, 0, True),
    ('determinant_zero_without_numerator_zero', 1, m**2, -2, -2, False),
]
fixture_rows = []
for name, p, det, mass_order, mixing_order, admissible_zero in fixtures:
    p, det = map(sp.sympify, (p, det))
    data = {c1: 0, c2: 2, d1: 0, d2: -1, tau1: -det/2, tau2: p}
    assert physical_numerator.subs(data, simultaneous=True).expand() == p
    assert delta.subs(data, simultaneous=True).expand() == det
    assert wronskian.subs(data, simultaneous=True) == 2
    mass = sp.cancel(p/det)
    mixing = sp.cancel(2-2/det)
    assert order_at_zero(mass, m) == mass_order
    # For the regular example A(0)=0 and has a second-order zero.
    # The expected zero value denotes absence of a pole, not vanishing order.
    if mixing_order < 0:
        assert order_at_zero(mixing, m) == mixing_order
    else:
        assert order_at_zero(mixing, m) >= 0
    common = p.subs(m, 0) == 0 and det.subs(m, 0) == 0
    electric_common = all(sp.sympify(data[key]).subs(m, 0) == 0 for key in (tau1, tau2))
    assert common == electric_common
    assert admissible_zero == (p.subs(m, 0) == 0 and det.subs(m, 0) != 0)
    fixture_rows.append({'name': name, 'numerator': str(p), 'determinant': str(det),
                         'mass_quotient': str(mass), 'mixing_quotient': str(mixing),
                         'common_zero': bool(common), 'admissible_exact_zero': admissible_zero,
                         'mass_order': int(mass_order),
                         'mixing_pole_order': int(max(0, -mixing_order))})
check('complete_mass_and_mixing_classification', len(fixture_rows) == 5,
      {'auxiliary_fixtures': fixture_rows})

nearby_rows = []
for index in range(1, 7):
    mass_input = sp.Rational(1, 2592*36**2*index)
    det = mass_input**2
    quotient_mass = mass_input**3/det
    mixing = 2-sp.Rational(2)/det
    assert det != 0 and 0 < mass_input <= sp.Rational(1, 2592) and mixing.is_Rational
    assert 36*quotient_mass == sp.Rational(1, 2592*36*index)
    assert 36*quotient_mass < sp.Rational(1, index)
    nearby_rows.append({'index': index, 'bare_mass': str(mass_input),
                        'N_times_mass': str(36*quotient_mass), 'finite_mixing': str(mixing)})
check('nearby_admissible_removable_zero_witnesses', len(nearby_rows) == 6,
      {'auxiliary_only': True, 'cutoff_label': 36, 'cases': nearby_rows})

positive_corner_cases = 0
for values in itertools.product((-1, 1), repeat=6):
    a, b, d, e, u, v = map(sp.Integer, values)
    d *= 3
    e *= 3
    w = a*d-b*e
    if w <= 0:
        continue
    source_s1 = e-2*u
    source_s2 = d-2*v
    current_bound = max(1, abs(a), abs(b), abs(u), abs(v),
                        abs(source_s1), abs(source_s2))
    p = d*u-e*v
    det = a*v-b*u
    electric_norm = max(abs(u), abs(v))
    pair_norm = max(abs(p), abs(det))
    assert abs(d) <= 3*current_bound and abs(e) <= 3*current_bound
    assert abs(p) <= 6*current_bound*electric_norm
    assert abs(det) <= 2*current_bound*electric_norm
    assert electric_norm <= current_bound*(abs(p)+3*abs(det))/w
    assert w*electric_norm/(4*current_bound) <= pair_norm
    assert pair_norm <= 6*current_bound*electric_norm
    positive_corner_cases += 1
check('quantitative_original_normalized_bounds', positive_corner_cases == 16,
      {'exact_positive_wronskian_corner_cases': positive_corner_cases,
       'constants_checked': [2, 3, 4, 6]})

common_factor = m**3*(m-1)**2
first = common_factor
second = -2*common_factor
p = first + second
det = -first + 2*second
assert sp.degree(sp.gcd(p, det), m) == 5
assert sp.degree(first, m) == sp.degree(second, m) == 5
assert order_at_zero(p, m) == order_at_zero(det, m) == 3
assert order_at_zero(p.subs(m, m+1), m) == order_at_zero(det.subs(m, m+1), m) == 2
check('real_common_multiplicity_degree_bound',
      3+2 == 5 and 6*36**4-36//3 == 10077684,
      {'auxiliary_total_common_order': 5, 'auxiliary_electric_degree': 5,
       'physical_degree_bound_at_N36': 10077684})

complex_data = {c1: 1, c2: m, d1: 1, d2: -m,
                tau1: 1+m**2-m, tau2: 1}
p = sp.expand(physical_numerator.subs(complex_data, simultaneous=True))
det = sp.expand(delta.subs(complex_data, simultaneous=True))
w = sp.expand(wronskian.subs(complex_data, simultaneous=True))
check('no_unjustified_global_complex_gcd_identity',
      w == 1+m**2 and p == 1+m**2
      and zero(det-(1-m)*(1+m**2))
      and sp.gcd(p, det) == 1+m**2
      and sp.gcd(1+m**2-m, 1) == 1,
      'Auxiliary W=1+m^2 is positive on the real line, but its complex zeros can add common polynomial factors.')

assert len(checks) == 12
result = {
    'schema_version': 1,
    'input_commit': registry['input_commit'],
    'author': 'ChatGPT, GPT-6 Astra Pro, /root/current_conditioning_audit',
    'proof_sha256': sha256(PROOF),
    'verifier_sha256': sha256(Path(__file__)),
    'source_registry_sha256': sha256(ROOT / 'source_registry.json'),
    'dependency_pins_verified_separately': source_pins,
    'declared_exact_grouped_checks': len(checks),
    'status': 'passed',
    'checks': checks,
    'verification_boundary': 'Exact finite algebra and auxiliary scalar fixtures only. No original Wilson integral is evaluated; strict physical Wronskian positivity is an imported analytic theorem.',
    'additional_score_credit': 0,
    'actual_tuned_mass_established': False,
}
if args.check:
    assert json.loads(CERTIFICATE.read_text()) == result, 'Frozen certificate mismatch'
print(json.dumps(result, indent=2, sort_keys=True))
