#!/usr/bin/env python3
"""Exact finite checks for complete one-link theta-interface estimates.

All eight fundamental and twelve physical Majorana rows remain in the
one-cell Wilson fixtures.  All sixteen probe boundary choices and all
2048 even physical source positions are checked.  Separate eight-row
Hermitian fixtures test multiple crossings and assigned-zero spikes;
they are expressly not Wilson gauge configurations.  No gauge integral,
arbitrary-volume theorem, critical mass or score is certified here.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path

import sympy as s
from sympy.physics.matrices import msigma
from sympy.polys.domains import QQ_I

HERE = Path(__file__).resolve().parent
CHECKS = []
z = s.Symbol('z', nonzero=True)
POLYNOMIALS = QQ_I.poly_ring(z)


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    CHECKS.append(name)


def expand(value):
    return value.applyfunc(s.expand) if isinstance(value, s.MatrixBase) else s.expand(value)


def circle_adjoint(matrix):
    return expand(matrix.conjugate().T.subs(s.conjugate(z), 1 / z))


def equal(left, right):
    return expand(left - right) == s.zeros(*left.shape)


def laurent_coefficients(value):
    value = s.cancel(value)
    numerator, denominator = s.fraction(value)
    denominator = s.Poly(denominator, z, domain=QQ_I)
    assert len(denominator.terms()) == 1
    (denominator_degree,), denominator_coefficient = denominator.terms()[0]
    numerator = s.Poly(numerator, z, domain=QQ_I)
    return {degree[0] - denominator_degree: s.cancel(coefficient / denominator_coefficient)
            for degree, coefficient in numerator.terms() if coefficient != 0}


def coefficient_matrix(matrix, frequency):
    return matrix.applyfunc(lambda v: laurent_coefficients(v).get(frequency, 0))


def clifford():
    gamma = [s.diag(1, 1, -1, -1)]
    for a in (1, 2, 3):
        gamma.append(s.BlockMatrix([[s.zeros(2), s.I * msigma(a)],
                                    [-s.I * msigma(a), s.zeros(2)]]).as_explicit())
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    pairing = s.BlockMatrix([[s.zeros(2), epsilon],
                             [epsilon, s.zeros(2)]]).as_explicit()
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    check('complete Clifford matrices and unchanged Majorana pairing',
          all(g.H == g and g.T * pairing == -pairing * g for g in gamma)
          and all(gamma[a] * gamma[b] + gamma[b] * gamma[a]
                  == 2 * int(a == b) * s.eye(4)
                  for a in range(4) for b in range(4))
          and gamma5.H == gamma5 and gamma5**2 == s.eye(4))
    return gamma, gamma5, pairing


def quaternion(real, vector):
    return expand(real * s.eye(2) + s.I * sum(
        (vector[a] * msigma(a + 1) for a in range(3)), s.zeros(2)))


def adjoint(matrix):
    generators = [-s.I * msigma(a) / 2 for a in (1, 2, 3)]
    return s.Matrix(3, 3, lambda a, b: s.expand(-2 * s.trace(
        generators[a] * matrix * generators[b] * circle_adjoint(matrix))))


def wilson(gamma, links, signs, mass):
    colors = links[0].rows
    answer = (mass + 4) * s.eye(4 * colors)
    for g, link, sign in zip(gamma, links, signs):
        answer -= sign * (s.kronecker_product(s.eye(4) - g, link)
                          + s.kronecker_product(s.eye(4) + g,
                                                circle_adjoint(link))) / 2
    return expand(answer)


def polynomial_pfaffians(matrix):
    """Every even complementary minor, in the original full row order."""
    entries = [[POLYNOMIALS.from_sympy(s.expand(z**2 * entry))
                for entry in row] for row in matrix.tolist()]

    @lru_cache(None)
    def pfaffian(rows):
        if not rows:
            return POLYNOMIALS.one
        return sum(((-1)**(position + 1) * entries[rows[0]][rows[position]]
                    * pfaffian(rows[1:position] + rows[position + 1:])
                    for position in range(1, len(rows))), POLYNOMIALS.zero)

    answer = {}
    for mask in range(1 << matrix.rows):
        source = tuple(a for a in range(matrix.rows) if mask & (1 << a))
        if len(source) % 2:
            continue
        complement = tuple(a for a in range(matrix.rows) if a not in source)
        polynomial = pfaffian(complement)
        answer[mask] = {degree[0] - len(complement): QQ_I.to_sympy(coefficient)
                        for degree, coefficient in polynomial.terms() if coefficient}
    return answer


def complete_matrix_checks(gamma, gamma5, pairing):
    links = [quaternion(s.Rational(3, 5), (s.Rational(4, 5), 0, 0)),
             quaternion(s.Rational(5, 13), (0, s.Rational(12, 13), 0)),
             quaternion(s.Rational(8, 17), (0, 0, s.Rational(15, 17))),
             quaternion(s.Rational(1, 2), (s.Rational(1, 2),) * 3)]
    check('complete compact noncommuting link fixture',
          all(equal(u.H * u, s.eye(2)) and u.det() == 1 for u in links)
          and not equal(links[0] * links[1], links[1] * links[0]))

    # Check every physical color generator and all four hopping directions.
    hopping_ranks = []
    physical_ranks = []
    circle_links = None
    for axis in (1, 2, 3):
        phase = (s.eye(2) + msigma(axis)) * z / 2 + (s.eye(2) - msigma(axis)) / (2 * z)
        assert equal(circle_adjoint(phase) * phase, s.eye(2)) and s.expand(phase.det()) == 1
        # exp(i s sigma_a) has derivative i sigma_a = -2 T_a at s=0.
        assert s.I * msigma(axis) == -2 * (-s.I * msigma(axis) / 2)
        for direction in range(4):
            moving = links.copy()
            moving[direction] = expand(phase * links[direction])
            h = expand(s.kronecker_product(gamma5, s.eye(2))
                       * wilson(gamma, moving, (1, 1, 1, 1), -1))
            assert equal(circle_adjoint(h), h)
            hopping_ranks.append([coefficient_matrix(h, j).rank() for j in (-1, 1)])
            physical = wilson(gamma, [adjoint(u) for u in moving], (-1, 1, 1, 1),
                              -s.Rational(1, 10) + s.I / 7)
            physical_ranks.append([coefficient_matrix(physical, j).rank() for j in (-2, 2)])
            if axis == 3 and direction == 0:
                circle_links = moving
    check('all three generators and four complete hops obey both rank-four bounds',
          len(hopping_ranks) == len(physical_ranks) == 12
          and all(rank <= 4 for ranks in hopping_ranks + physical_ranks for rank in ranks))

    determinant_supports = []
    selected_determinant = None
    for signs in product((-1, 1), repeat=4):
        h = expand(s.kronecker_product(gamma5, s.eye(2))
                   * wilson(gamma, circle_links, signs, -1))
        determinant = s.cancel(h.det(method='domain-ge'))
        support = sorted(laurent_coefficients(determinant))
        determinant_supports.append({'boundary_signs':list(signs),'support':support})
        assert support and min(support) >= -4 and max(support) <= 4
        if signs == (1, 1, 1, 1):
            selected_determinant = determinant
    check('all sixteen complete eight-row Wilson determinants have degree at most four',
          len(determinant_supports) == 16)

    physical = wilson(gamma, [adjoint(u) for u in circle_links], (-1, 1, 1, 1),
                      -s.Rational(1, 10) + s.I / 7)
    pairing_full = s.kronecker_product(pairing, s.eye(3))
    skew = expand(pairing_full * physical)
    check('complete twelve-row physical matrix remains skew at complex mass',
          skew.rows == 12 and skew.T == -skew)
    coefficients = polynomial_pfaffians(skew)
    check('all 2048 even source positions have only even frequencies from minus four to four',
          len(coefficients) == 2048
          and all(all(-4 <= exponent <= 4 and exponent % 2 == 0 for exponent in item)
                  for item in coefficients.values())
          and coefficients[(1 << 12) - 1] == {0:s.Integer(1)})
    vacuum = sum((value * z**exponent for exponent, value in coefficients[0].items()), s.Integer(0))
    check('full physical Pfaffian square equals the complete determinant',
          s.cancel(vacuum**2 - skew.det(method='domain-ge')) == 0)
    histogram = Counter('zero' if not item else str(max(abs(k) for k in item))
                        for item in coefficients.values())
    return {'fundamental_rows':8,'physical_majorana_rows':12,'probe_boundary_choices':16,
            'rank_cases_per_representation':12,'fundamental_frequency_ranks':hopping_ranks,
            'adjoint_frequency_ranks':physical_ranks,'probe_determinant_supports':determinant_supports,
            'complete_even_source_positions':2048,'physical_source_degree_histogram':dict(sorted(histogram.items())),
            'physical_vacuum_frequency_support':sorted(coefficients[0]),
            'full_periodic_probe_determinant_coefficients':{
                str(k):str(v) for k,v in sorted(laurent_coefficients(selected_determinant).items())}}


def crossing_checks():
    sine = (z - 1 / z) / (2 * s.I)
    complete = s.diag(sine, sine, sine, sine, 1, 1, -1, -1)
    polynomial = s.factor(z**4 * complete.det())
    check('full eight-row multiple crossing attains eight total determinant multiplicities',
          s.expand(polynomial - (z**2 - 1)**4 / 16) == 0
          and complete.subs(z, 1).rank() == complete.subs(z, -1).rank() == 4
          and coefficient_matrix(complete, 1).rank() == coefficient_matrix(complete, -1).rank() == 4)
    positive_half_eigenvalues = list(complete.subs(z, s.I).diagonal())
    negative_half_eigenvalues = list(complete.subs(z, -s.I).diagonal())
    charges = [-sum(s.sign(x) for x in values) / 2
               for values in (positive_half_eigenvalues, negative_half_eigenvalues)]
    check('complete crossing sign counts give four at each wall and essential variation eight',
          charges == [-2, 2] and 2 * abs(charges[0] - charges[1]) == 8)

    spike = s.diag(1 - (z + 1 / z) / 2, 1, 1, 1, 1, 1, 1, 1)
    identically_singular = s.diag(0, 1, 1, 1, 1, 1, 1, 1)
    check('assigned-zero spike and identically singular full fiber are distinct from crossing jumps',
          spike.subs(z, 1).rank() == 7
          and spike.subs(z, s.I) == s.eye(8)
          and spike.subs(z, -s.I) == s.eye(8)
          and s.factor(z * spike.det()) == -(z - 1)**2 / 2
          and identically_singular.det() == 0 and identically_singular.rank() == 7)

    # Charge -2 on (0, pi), +2 on (pi, 2 pi); original X = -(1/2)d/ds.
    theta = s.Symbol('theta', real=True)
    right_phase, left_phase = s.exp(-2 * s.I * theta), s.exp(2 * s.I * theta)
    circle_test_derivative_integral = -2 * right_phase + 2 * left_phase
    jump_test_sum = (right_phase - left_phase) - (left_phase - right_phase)
    pairing = circle_test_derivative_integral / (4 * s.pi)
    check('seam-inclusive interface pairing has the original minus sign and four-pi normalization',
          s.simplify(pairing + jump_test_sum / (4 * s.pi)) == 0
          and s.simplify(s.expand_complex(pairing - s.I * s.sin(2 * theta) / s.pi)) == 0
          and s.simplify(s.expand_complex(pairing.subs(theta, s.pi / 3)
                                         - s.I * s.sqrt(3) / (2 * s.pi))) == 0)
    return {'fixture_type':'Complete eight-row algebraic Hermitian stress fixtures, not Wilson configurations',
            'crossing_polynomial':str(polynomial),'circle_roots':{'1':4,'-1':4},
            'one_sided_charges':[str(x) for x in charges],'essential_charge_variation':8,
            'spike_assigned_charge':0,'spike_charge_on_both_open_sides':-4,
            'spike_essential_variation':0,'spike_pointwise_variation':8,
            'identically_singular_declared_charge':0,
            'test_pairing_at_theta_pi_over_three':'I*sqrt(3)/(2*pi)'}


def evaluation_kernel_checks():
    x = s.Symbol('x', real=True)
    kernels = {}
    for degree in (4, 8):
        kernel = s.expand(sum((s.Rational(2 * n + 1, 2) * s.legendre(n, 0)
                               * s.legendre(n, x) for n in range(degree + 1)), s.Integer(0)))
        assert all(s.integrate(kernel * x**j, (x, -1, 1)) == int(j == 0)
                   for j in range(degree + 1))
        assert s.integrate(kernel**2, (x, -1, 1)) == kernel.subs(x, 0)
        kernels[str(degree)] = {'polynomial':str(kernel),'evaluation_constant':str(kernel.subs(x, 0)),
                               'moment_count':degree + 1,'extremizer_squared_norm':str(s.integrate(kernel**2, (x, -1, 1)))}
    check('complete quartic and octic evaluation kernels reproduce every coefficient and their exact extremizers',
          kernels['4']['evaluation_constant'] == '225/128'
          and kernels['8']['evaluation_constant'] == '99225/32768')
    triangle = sum((s.Rational(2 * n + 1, 2) * abs(s.legendre(n, 0)) for n in range(9)), s.Integer(0))
    check('octic kernel Legendre triangle constant is exactly 1995 over 256 and below eight',
          triangle == s.Rational(1995, 256) and triangle < 8)
    kernels['octic_legendre_triangle_constant'] = str(triangle)
    return kernels


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true', help='Author the frozen exact certificate; default is read-only replay')
    args = parser.parse_args()
    gamma, gamma5, pairing = clifford()
    certificate = {
        'scientific_parent':'9b4dac37de58729ce0734963ab47e287e1cfee33',
        'author':'ChatGPT, GPT-6 Astra Pro, /root/theta_lattice',
        'scope':'Exact finite complete-matrix, crossing and polynomial-evaluation fixtures only; no arbitrary-volume proof or score is certified.',
        'complete_wilson_circle':complete_matrix_checks(gamma, gamma5, pairing),
        'multiple_crossings_and_spikes':crossing_checks(),
        'weighted_evaluation_kernels':evaluation_kernel_checks(),
        'checks':CHECKS,
        'declared_check_count':len(CHECKS),
        'program_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'proof_sha256':hashlib.sha256((HERE/'full_link_theta_variation.md').read_bytes()).hexdigest()
    }
    path = HERE/'full_link_theta_variation_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate,indent=2)+'\n')
    else:
        assert json.loads(path.read_text()) == certificate, 'Frozen certificate mismatch'
    print(json.dumps({'passed':True,'declared_checks':len(CHECKS),
                      'complete_even_source_positions':2048,
                      'mode':'author certificate generation' if args.write else 'read-only replay'}))


if __name__ == '__main__':
    main()
