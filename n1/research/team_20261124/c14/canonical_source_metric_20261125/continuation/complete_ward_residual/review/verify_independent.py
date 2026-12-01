"""Distinct exact checks of the complete physical Wilson defect.

Reviewer: ChatGPT, GPT-6 Astra Pro, /root/milestone_route_audit.
The original N=6 field space is retained. The finite matrices below encode
the complete finite support of one original link derivative; all other
original entries are exactly zero. No gauge integral or Ward root is tested.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import hashlib
import importlib.util
import json
import sys

import sympy as s

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('reviewed_complete_defect', HERE.parent / 'ward_defect.py')
d = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = d
spec.loader.exec_module(d)
w = d.w
p = w.WilsonWardProgram(6, 2)

pauli = (s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
generator = tuple(-s.I * value / 2 for value in pauli)
gamma = [s.diag(1, 1, -1, -1)]
for value in pauli:
    gamma.append(s.BlockMatrix([[s.zeros(2), s.I * value],
                               [-s.I * value, s.zeros(2)]]).as_explicit())
charge = s.Matrix([[0, 0, 0, 1], [0, 0, -1, 0],
                   [0, 1, 0, 0], [-1, 0, 0, 0]])


def rational(value):
    return s.Rational(value.numerator, value.denominator)


def pair(value):
    value = s.expand(value)
    real, imaginary = value.as_real_imag()
    return Q(real), Q(imaginary)


@lru_cache(None)
def fundamental(quaternion):
    answer = rational(quaternion[0]) * s.eye(2)
    for i in range(3):
        answer -= s.I * rational(quaternion[i + 1]) * pauli[i]
    return answer


@lru_cache(None)
def exact_rotation(quaternion):
    matrix = fundamental(quaternion)
    return s.Matrix(3, 3, lambda a, b: s.expand(-2 * s.trace(
        generator[a] * matrix * generator[b] * matrix.H)))


choices = tuple(tuple(Q(x, 3) for x in values) for values in
                ((1, 2, 2, 0), (2, 1, -2, 0),
                 (1, 0, 2, -2), (-2, 2, 0, 1)))
links = [choices[(site[0] + 2 * site[1] + 3 * site[2] + site[3] + direction) % 4]
         for site in p.sites() for direction in range(4)]
assert len(links) == 5184 and all(sum(x*x for x in value) == 1 for value in links)
evaluation = w.GaugeEvaluation(p, links)
full = d.FullDefect(evaluation)
locations = ((0, 0, 0, 0), (5, 0, 0, 0))

# Force from fundamental 2x2 matrices and the original -2 tr derivative.
# Reconstruct all oriented original plaquettes independently of FullDefect.incident.
plaquettes = []
for site in p.sites():
    for first in range(4):
        for second in range(first + 1, 4):
            word, endpoint = p.gauge_path(site, (first + 1, second + 1,
                                                -first - 1, -second - 1))
            assert endpoint == site
            plaquettes.append(word)
force_checks = 0
matrix_entry_checks = 0
norm_rank_checks = 0
for site in locations:
    for direction in range(4):
        link = p.link_index(site, direction)
        incident = [word for word in plaquettes if any(abs(entry) - 1 == link for entry in word)]
        assert len(incident) == 6
        force = []
        for color in range(3):
            value = 0
            for word in incident:
                for position, entry in enumerate(word):
                    if abs(entry) - 1 != link:
                        continue
                    matrix = s.eye(2)
                    for cursor, other in enumerate(word):
                        factor = fundamental(links[abs(other) - 1])
                        if other < 0:
                            factor = factor.H
                        if cursor == position:
                            factor = (generator[color] * factor if other > 0
                                      else -factor * generator[color])
                        matrix *= factor
                    value -= 2 * s.trace(matrix)
            value = s.expand(value)
            assert value == rational(full.link_force(link, color))
            force.append(value)
            force_checks += 1

            # Independent Lie derivative of R_ab=-2 tr(T_a U T_b U^dagger).
            unitary = fundamental(links[link])
            derivative = s.Matrix(3, 3, lambda a, b: s.expand(-2 * s.trace(
                generator[a] * (generator[color] * unitary * generator[b] * unitary.H
                                - unitary * generator[b] * unitary.H * generator[color]))))
            spin_minus = (s.eye(4) - gamma[direction]) / 2
            spin_plus = (s.eye(4) + gamma[direction]) / 2
            seam = p.spinor_seam(site, direction)
            forward = -seam * s.kronecker_product(derivative, spin_minus)
            reverse = -seam * s.kronecker_product(derivative.T, spin_plus)
            matrix = s.BlockMatrix([[s.zeros(12), forward],
                                    [reverse, s.zeros(12)]]).as_explicit()
            gram = matrix.H * matrix
            assert gram * gram == gram and s.trace(gram) == 8
            norm_rank_checks += 1
            quadratic = s.kronecker_product(s.eye(2), s.kronecker_product(s.eye(3), charge)) * matrix
            assert quadratic.T == -quadratic
            head = p.neighbor(site, direction)
            coordinates = [p.coordinate_index(endpoint, a, alpha)
                           for endpoint in (site, head) for a in range(3) for alpha in range(4)]
            actual = full.differentiated_quadratic(link, color)
            expected = {}
            for first, second in product(range(24), repeat=2):
                coefficient = pair(quadratic[first, second])
                if coefficient != w.ZERO:
                    d.exterior_add(expected, (coordinates[first], coordinates[second]), coefficient)
                matrix_entry_checks += 1
            assert actual == expected
        assert sum(value * value for value in force) <= 144

# A local, periodic gauge transformation, including a temporal seam endpoint.
identity = (Q(1), Q(0), Q(0), Q(0))
local_transform = {(0, 0, 0, 0): choices[0], (5, 0, 0, 0): choices[2],
                   (0, 1, 0, 0): choices[3]}
transformed_links = []
for site in p.sites():
    for direction in range(4):
        head = p.neighbor(site, direction)
        left = local_transform.get(site, identity)
        right = local_transform.get(head, identity)
        transformed = w.quaternion_multiply(w.quaternion_multiply(
            left, links[p.link_index(site, direction)]), w.quaternion_inverse(right))
        assert fundamental(transformed) == (fundamental(left) * fundamental(
            links[p.link_index(site, direction)]) * fundamental(right).H).applyfunc(s.expand)
        transformed_links.append(transformed)
transformed = d.FullDefect(w.GaugeEvaluation(p, transformed_links))


@lru_cache(None)
def original_field(index):
    site = p.coordinate_site(index)
    color, spin = (index % 12) // 4, index % 4
    rotation = exact_rotation(local_transform.get(site, identity))
    return {(p.coordinate_index(site, other, spin),): pair(rotation[color, other])
            for other in range(3) if rotation[color, other]}


def substitute_all_fields(polynomial):
    result = {}
    for word, coefficient in polynomial.items():
        term = {(): coefficient}
        for index in word:
            term = d.exterior_product(term, original_field(index))
        result = d.exterior_sum((result, 1), (term, 1))
    return result


covariance_checks = 0
cubic_nonzero = 0
row_bound_checks = 0
for site in locations:
    linear, cubic = full.b0(site)
    changed_linear, changed_cubic = transformed.b0(site)
    for alpha in range(4):
        assert substitute_all_fields(changed_linear[alpha]) == linear[alpha]
        assert substitute_all_fields(changed_cubic[alpha]) == cubic[alpha]
        assert cubic[alpha]
        covariance_checks += 2
        cubic_nonzero += 1
        assert sum(a*a + b*b for a, b in linear[alpha].values()) <= 192**2
        row_bound_checks += 1
    for name, bound in (('chi', 12), ('S', 12), ('T', 6)):
        for row in full.current(site, name):
            assert sum(a*a + b*b for a, b in row.values()) <= bound**2
            row_bound_checks += 1

certificate = {
    'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/milestone_route_audit',
    'period': p.period, 'separation': p.separation,
    'full_original_volume': p.volume, 'full_original_links': p.link_count,
    'full_original_Majorana_dimension': p.majorana_dimension,
    'background': 'full noncommuting rational SU(2), quaternion entries with denominator 3',
    'independent_fundamental_force_components': force_checks,
    'complete_link_derivative_entries_checked': matrix_entry_checks,
    'exact_complete_link_derivative_norm_one_rank_eight_checks': norm_rank_checks,
    'local_gauge_covariance_full_linear_and_cubic_spinor_checks': covariance_checks,
    'nonzero_cubic_spinor_polynomials': cubic_nonzero,
    'exact_observed_full_row_norm_upper_bound_checks': row_bound_checks,
    'all_original_spinor_positions_and_seam_signs_retained': True,
    'analytic_derivative_inequality_proved_by_finite_replay': False,
    'compact_gauge_integral_or_physical_Ward_root_executed': False,
}
(HERE / 'independent_certificate.json').write_text(json.dumps(certificate, indent=2) + '\n')
print(json.dumps(certificate, indent=2))
