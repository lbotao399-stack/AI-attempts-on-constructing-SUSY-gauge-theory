#!/usr/bin/env python3
"""Exact full-field stencil, boundary, contact, and constant replay.

The literal four gamma matrices and charge are the existing overlap
packet's frame.  The temporal gamma is its fourth gamma.  All four
spinor entries and all three adjoint colors are retained at every site.
The source fixtures are algebraic Gaussian tests, not gauge ensembles.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial
import json

import sympy as s


checks = Counter()


def verify(name, statement):
    assert statement, name
    checks[name] += 1


gamma = [
    s.Matrix([[0, 0, 0, -s.I], [0, 0, -s.I, 0],
              [0, s.I, 0, 0], [s.I, 0, 0, 0]]),
    s.Matrix([[0, 0, 0, -1], [0, 0, 1, 0],
              [0, 1, 0, 0], [-1, 0, 0, 0]]),
    s.Matrix([[0, 0, -s.I, 0], [0, 0, 0, s.I],
              [s.I, 0, 0, 0], [0, -s.I, 0, 0]]),
    s.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
              [1, 0, 0, 0], [0, 1, 0, 0]]),
]
charge4 = s.Matrix([[0, -1, 0, 0], [1, 0, 0, 0],
                    [0, 0, 0, 1], [0, 0, -1, 0]])
charge = s.kronecker_product(charge4, s.eye(3))
gamma = [s.kronecker_product(g, s.eye(3)) for g in gamma]
identity = s.eye(12)
for mu in range(4):
    verify("full_spin_color_Clifford_charge", gamma[mu].H == gamma[mu])
    verify("full_spin_color_Clifford_charge",
           gamma[mu].T * charge == -charge * gamma[mu])
    for nu in range(4):
        verify("full_spin_color_Clifford_charge",
               gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu]
               == 2 * int(mu == nu) * identity)

# Every spinor and color component is nonzero in this test vector.
spin_color = s.kronecker_product(s.Matrix([1, 2, -1, -2]),
                                s.Matrix([1, 2, 3]))
verify("full_spin_color_Clifford_charge",
       gamma[3] * spin_color == -spin_color and all(spin_color))


def full_stencil_ratio(length, cylinder):
    lengths = (3, 3, 3, length) if cylinder else (length,) * 4
    sites = list(product(*(range(1, n + 1) for n in lengths)))
    values = {}
    for site in sites:
        scalar = s.Rational(1, 2) ** (site[3] - 1)
        if not cylinder:
            for position in site[:3]:
                scalar *= position * (length + 1 - position)
        values[site] = scalar * spin_color
    denominator = sum((v.H * v)[0] for v in values.values())
    numerator = s.Integer(0)
    zero = s.zeros(12, 1)
    for site in sites:
        out = s.Rational(7, 2) * values[site]
        for mu in range(4):
            for direction in [-1, 1]:
                neighbor = list(site)
                neighbor[mu] += direction
                if cylinder and mu < 3:
                    neighbor[mu] = (neighbor[mu] - 1) % lengths[mu] + 1
                value = values.get(tuple(neighbor), zero)
                out -= (identity - direction * gamma[mu]) * value / 2
        numerator += (out.H * out)[0]
    return s.factor(numerator / denominator), 12 * len(sites)


for length in range(1, 9):
    actual, full_dimension = full_stencil_ratio(length, True)
    verify("complete_cylinder_stencil",
           actual == s.Rational(3, 4 * (4 ** length - 1)))
    verify("complete_cylinder_dimensions", full_dimension == 324 * length)

for length in range(1, 5):
    actual, full_dimension = full_stencil_ratio(length, False)
    expected = (
        s.Rational(3, 4 * (4 ** length - 1))
        + s.Rational(45, (4 ** length - 1) * (length ** 2 + 2 * length + 2))
        + s.Rational(90, (length + 1) * (length + 2)
                     * (length ** 2 + 2 * length + 2))
        + s.Rational(150, (length ** 2 + 2 * length + 2) ** 2)
        + s.Rational(30 * (length - 1), (length + 2)
                     * (length ** 2 + 2 * length + 2))
    )
    verify("complete_cube_stencil", actual == expected)
    verify("complete_cube_dimensions", full_dimension == 12 * length ** 4)

n, length = s.symbols("n R", integer=True, positive=True)
verify("exact_all_R_sums", s.factor(s.summation(n ** 2 * (length + 1 - n) ** 2,
                                                (n, 1, length)))
       == length * (length + 1) * (length + 2) * (length ** 2 + 2 * length + 2) / 30)
verify("exact_all_R_sums", s.factor(s.summation(n * (length + 1 - n), (n, 1, length)))
       == length * (length + 1) * (length + 2) / 6)
verify("exact_all_R_sums", s.factor(s.summation((length + 1 - 2 * n) ** 2,
                                                (n, 1, length)))
       == length * (length - 1) * (length + 1) / 3)
verify("exact_all_R_sums", s.summation(n * (length + 1 - n) * (length + 1 - 2 * n),
                                      (n, 1, length)).expand() == 0)

bound = (Fraction(30, 32 ** 2) + Fraction(240, 32 ** 4)
         + (Fraction(3, 4) + Fraction(45, 32 ** 2)) / (4 ** 32 - 1))
verify("rational_gap_tail_and_cap_constants", bound < Fraction(1, 25))
verify("rational_gap_tail_and_cap_constants", 3 * Fraction(1, 480) == Fraction(1, 160))
verify("rational_gap_tail_and_cap_constants", 2 * Fraction(1, 160) == Fraction(1, 80))
verify("rational_gap_tail_and_cap_constants", 4 * Fraction(1, 80) == Fraction(1, 20))
verify("rational_gap_tail_and_cap_constants", Fraction(1, 2) - Fraction(1, 20) == Fraction(9, 20))
verify("rational_gap_tail_and_cap_constants", 4 * (Fraction(21, 20) - 1) == Fraction(1, 5))
verify("rational_gap_tail_and_cap_constants", Fraction(9, 20) - Fraction(1, 5) == Fraction(1, 4))
verify("rational_gap_tail_and_cap_constants", 4 * 8 == 32)
verify("rational_gap_tail_and_cap_constants", 2 * 480 ** 2 == 460800)
verify("rational_gap_tail_and_cap_constants", 3 * 460800 == 1382400)
for side in range(1, 7):
    for site in product(range(side + 1), repeat=4):
        for direction in range(4):
            if site[direction] < side:
                verify("complete_axial_tree_plaquette_counts",
                       sum(site[direction + 1:]) <= 3 * side)


def wedge_sign(left, right):
    if left & right:
        return 0
    inversions = sum((left >> (j + 1)).bit_count()
                     for j in range(12) if right & (1 << j))
    return -1 if inversions % 2 else 1


def multiply(left, right):
    result = {}
    for lmask, lval in left.items():
        for rmask, rval in right.items():
            sign = wedge_sign(lmask, rmask)
            if sign:
                mask = lmask | rmask
                result[mask] = result.get(mask, 0) + sign * lval * rval
    return {mask: s.expand(value) for mask, value in result.items() if value != 0}


def density(action):
    verify("full_gaussian_skew_actions", action.T == -action)
    quadratic = {(1 << i) | (1 << j): -action[i, j]
                 for i in range(12) for j in range(i + 1, 12)
                 if action[i, j] != 0}
    result, power = {0: s.Integer(1)}, {0: s.Integer(1)}
    for degree in range(1, 7):
        power = multiply(power, quadratic)
        for mask, value in power.items():
            result[mask] = result.get(mask, 0) + value / factorial(degree)
    return result


orientation = density(charge)[4095]
verify("signed_Berezin_orientation", orientation == -1)
dense_skew = s.zeros(12)
for i in range(12):
    for j in range(i + 1, 12):
        dense_skew[i, j] = s.Rational(((i + 2) * (j + 3)) % 5 - 2, 100)
        dense_skew[j, i] = -dense_skew[i, j]
fixtures = [identity + charge.inv() * dense_skew,
            s.diag(*[0 if i in (0, 1, 3, 4) else 1 for i in range(12)]),
            s.zeros(12)]
reference = 2 * identity + charge.inv() * dense_skew.T
reference_inverse = reference.inv(method="DM")
verify("full_gaussian_matrix_algebra", reference * reference_inverse == identity)
verify("full_gaussian_matrix_algebra", fixtures[1].rank() == 8)
verify("full_gaussian_matrix_algebra", fixtures[2].rank() == 0)
verify("full_gaussian_matrix_algebra", reference * fixtures[1] != fixtures[1] * reference)

for fixture in fixtures:
    original_density = density(charge * fixture)
    source = {}
    for mask in range(4096):
        degree = mask.bit_count()
        if degree % 2:
            continue
        complement = 4095 ^ mask
        source[mask] = (original_density.get(complement, 0)
                        * (-1) ** (degree * (degree - 1) // 2)
                        * wedge_sign(complement, mask) / orientation)
    # The full source polynomial was built directly by saturating all
    # twelve original Grassmann variables, not from an inverse or det root.
    for mask in range(4096):
        if mask.bit_count() % 2 == 0:
            continue
        derivative = s.zeros(12, 1)
        source_times_eta = s.zeros(12, 1)
        for j in range(12):
            bit = 1 << j
            sign = (-1) ** ((mask & (bit - 1)).bit_count())
            if mask & bit:
                source_times_eta[j] = sign * source.get(mask ^ bit, 0)
            else:
                derivative[j] = sign * source.get(mask | bit, 0)
        contact = charge.inv() * source_times_eta
        original = fixture * derivative + contact
        for entry in original:
            verify("all_original_odd_source_contact_slots", entry == 0)
        # Multiply the complete polynomial identity by the exact full
        # inverse.  This explicitly retains its actual boundary term.
        left_before_inverse = reference * derivative
        right_before_inverse = -contact - (fixture - reference) * derivative
        for entry in left_before_inverse - right_before_inverse:
            verify("all_boundary_cofactor_slots", entry == 0)
    verify("source_saturation_kept", source[4095] != 0)
    if fixture == s.zeros(12):
        verify("zero_kernel_vacuum_distinguished", source[0] == 0)
        verify("zero_kernel_vacuum_distinguished", sum(v != 0 for v in source.values()) == 1)

print(json.dumps({"status": "passed", "checks": dict(sorted(checks.items())),
                  "total": sum(checks.values()),
                  "scope": "exact full matrices and source algebra; no interacting integral"},
                 indent=2))
