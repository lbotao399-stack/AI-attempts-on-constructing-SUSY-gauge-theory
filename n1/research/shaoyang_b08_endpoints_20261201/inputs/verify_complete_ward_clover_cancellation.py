#!/usr/bin/env python3
"""Exact original-source contact check on the admitted N=36 torus.

The links alternate in time; all other links, colors and spinor
variables remain in the original model.  Locality and period two
reduce the full polynomial equality to the checked representatives.
The physical Haar integral and its signs are not evaluated.
"""

from functools import lru_cache
import json

import sympy as sp


N = 36
I = sp.I
ID2 = sp.eye(2)
ID4 = sp.eye(4)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -I], [I, 0]]),
    sp.diag(1, -1),
)
GENERATORS = tuple(-I * sigma / 2 for sigma in PAULI)
GAMMA = (sp.diag(1, 1, -1, -1),) + tuple(
    sp.BlockMatrix([[sp.zeros(2), I * sigma], [-I * sigma, sp.zeros(2)]]).as_explicit()
    for sigma in PAULI
)
CHARGE_CONJUGATION = GAMMA[0] * GAMMA[2]
ADJOINT_GENERATORS = tuple(sp.Matrix(3, 3, lambda a, b: sp.expand(
    -2 * sp.trace(GENERATORS[a] * (generator * GENERATORS[b] - GENERATORS[b] * generator))
)) for generator in GENERATORS)


def equal(left, right):
    assert left.shape == right.shape
    assert all(sp.expand(entry) == 0 for entry in left - right)


def shifted(site, direction, orientation):
    result = list(site)
    result[direction] = (result[direction] + orientation) % N
    return tuple(result)


@lru_cache(None)
def link(site, direction):
    if direction != 1:
        return ID2
    sign = (-1) ** site[0]
    return (3 * ID2 - 4 * I * sign * PAULI[2]) / 5


@lru_cache(None)
def adjoint_link(site, direction):
    value = link(site, direction)
    return sp.Matrix(3, 3, lambda a, b: sp.expand(
        -2 * sp.trace(GENERATORS[a] * value * GENERATORS[b] * value.H)
    ))


def path_and_derivative(site, path, varied_edge=None, color=None):
    start = site
    value = ID2
    derivative = sp.zeros(2)
    occurrences = 0
    for direction, orientation in path:
        if orientation == 1:
            edge = (site, direction)
            factor = link(*edge)
            differentiated_factor = GENERATORS[color] * factor if edge == varied_edge else sp.zeros(2)
            site = shifted(site, direction, 1)
        else:
            site = shifted(site, direction, -1)
            edge = (site, direction)
            factor = link(*edge).H
            differentiated_factor = -factor * GENERATORS[color] if edge == varied_edge else sp.zeros(2)
        occurrences += int(edge == varied_edge)
        derivative = (derivative * factor + value * differentiated_factor).applyfunc(sp.expand)
        value = (value * factor).applyfunc(sp.expand)
    assert site == start
    return value, derivative, occurrences


def full_clover(site, first, second):
    paths = (
        ((first, 1), (second, 1), (first, -1), (second, -1)),
        ((second, 1), (first, -1), (second, -1), (first, 1)),
        ((first, -1), (second, -1), (first, 1), (second, 1)),
        ((second, -1), (first, 1), (second, 1), (first, -1)),
    )
    leaves = [path_and_derivative(site, path)[0] for path in paths]
    curvature = sum((leaf - leaf.H for leaf in leaves), sp.zeros(2)) / 8
    return curvature.applyfunc(sp.expand), leaves


@lru_cache(None)
def full_action_derivative(site, direction, color):
    """Differentiate all six plaquettes containing this original link."""
    derivative = 0
    touched = 0
    for other_direction in range(4):
        if other_direction == direction:
            continue
        first, second = sorted((direction, other_direction))
        path = ((first, 1), (second, 1), (first, -1), (second, -1))
        for base in (site, shifted(site, other_direction, -1)):
            _, differentiated, occurrences = path_and_derivative(
                base, path, (site, direction), color
            )
            assert occurrences == 1
            derivative -= 2 * sp.trace(differentiated)
            touched += 1
    assert touched == 6
    return sp.expand(derivative)


def endpoint_force(site, direction):
    previous = shifted(site, direction, -1)
    outgoing = sp.Matrix([full_action_derivative(site, direction, color) for color in range(3)])
    incoming = sp.Matrix([full_action_derivative(previous, direction, color) for color in range(3)])
    return (-(outgoing + adjoint_link(previous, direction).T * incoming) / 2).applyfunc(sp.expand)


def grassmann_add(polynomial, ordered_variables, coefficient):
    if len(set(ordered_variables)) != len(ordered_variables) or coefficient == 0:
        return
    inversions = sum(ordered_variables[i] > ordered_variables[j]
                     for i in range(len(ordered_variables)) for j in range(i + 1, len(ordered_variables)))
    monomial = tuple(sorted(ordered_variables))
    polynomial[monomial] = sp.expand(polynomial.get(monomial, 0) + (-1) ** inversions * coefficient)


@lru_cache(None)
def full_bilinear_link_derivative(site, direction, color):
    """The complete polynomial lambda^T C (X_link D_W) lambda."""
    target = shifted(site, direction, 1)
    seam = -1 if direction == 0 and site[0] == N - 1 else 1
    transport = adjoint_link(site, direction)
    differentiated = ADJOINT_GENERATORS[color] * transport
    forward = -sp.Rational(seam, 2) * sp.kronecker_product(
        CHARGE_CONJUGATION * (ID4 - GAMMA[direction]), differentiated
    )
    backward = sp.Rational(seam, 2) * sp.kronecker_product(
        CHARGE_CONJUGATION * (ID4 + GAMMA[direction]), transport.T * ADJOINT_GENERATORS[color]
    )
    polynomial = {}
    for base, neighbor, matrix in ((site, target, forward), (target, site, backward)):
        for row in range(12):
            for column in range(12):
                grassmann_add(polynomial, (base + (row // 3, row % 3),
                                            neighbor + (column // 3, column % 3)), matrix[row, column])
    return {monomial: coefficient for monomial, coefficient in polynomial.items() if coefficient != 0}


def complete_cubic_contact(site):
    """All four output polynomials, after their common original g^2/4."""
    outputs = [dict() for _ in range(4)]
    for direction in range(4):
        previous = shifted(site, direction, -1)
        inverse_transport = adjoint_link(previous, direction).T
        for color in range(3):
            differentiated = dict(full_bilinear_link_derivative(site, direction, color))
            for incoming_color in range(3):
                weight = inverse_transport[color, incoming_color]
                for monomial, coefficient in full_bilinear_link_derivative(previous, direction, incoming_color).items():
                    differentiated[monomial] = sp.expand(differentiated.get(monomial, 0) + weight * coefficient)
            for output in range(4):
                for input_spin in range(4):
                    weight = GAMMA[direction][output, input_spin]
                    for monomial, coefficient in differentiated.items():
                        grassmann_add(outputs[output], (site + (input_spin, color),) + monomial,
                                      weight * coefficient)
    return [{monomial: coefficient for monomial, coefficient in polynomial.items() if coefficient != 0}
            for polynomial in outputs]


def main():
    equal(CHARGE_CONJUGATION.T, -CHARGE_CONJUGATION)
    for gamma in GAMMA:
        equal(gamma.T * CHARGE_CONJUGATION, -CHARGE_CONJUGATION * gamma)
    checked_clovers = 0
    checked_forces = 0
    cubic_counts = []
    # Both time parities and both ends of the original antiperiodic seam.
    for time in (0, 1, N - 1):
        site = (time, 0, 0, 0)
        sign = (-1) ** time
        for direction in range(4):
            equal(link(site, direction) * link(site, direction).H, ID2)
            assert sp.expand(link(site, direction).det()) == 1
        for first in range(4):
            for second in range(first + 1, 4):
                curvature, leaves = full_clover(site, first, second)
                equal(curvature, sp.zeros(2))
                if (first, second) == (0, 1):
                    equal(leaves[0], link(site, 1).H ** 2)
                    equal(leaves[1], link(site, 1) ** 2)
                    equal(leaves[2], link(site, 1) ** 2)
                    equal(leaves[3], link(site, 1).H ** 2)
                    assert sp.expand(2 * (2 - sp.trace(leaves[0]))) == sp.Rational(128, 25)
                checked_clovers += 1
        for direction in range(4):
            expected = sp.Matrix([0, 0, -sp.Rational(96, 25) * sign if direction == 1 else 0])
            equal(endpoint_force(site, direction), expected)
            for color in range(3):
                expected_derivative = sp.Rational(96, 25) * sign if direction == 1 and color == 2 else 0
                assert full_action_derivative(site, direction, color) == expected_derivative
                checked_forces += 1
        linear_current = sp.Rational(96, 25) * sign * GAMMA[1]
        assert all(any(linear_current[output, spin] != 0 for spin in range(4)) for output in range(4))
        cubic = complete_cubic_contact(site)
        assert all(polynomial for polynomial in cubic)
        assert all(len(monomial) == 3 for polynomial in cubic for monomial in polynomial)
        cubic_counts.append([len(polynomial) for polynomial in cubic])
        # A linear coefficient cannot be cancelled by these retained cubic monomials.
        assert all(len(monomial) != 1 for polynomial in cubic for monomial in polynomial)
    print(json.dumps({
        "status": "pass",
        "exact_groups": 2,
        "admitted_period": N,
        "all_six_four_leaf_clovers_at_each_representative": checked_clovers,
        "full_action_link_derivatives_all_directions_colors": checked_forces,
        "plaquettes_differentiated_per_link": 6,
        "nonzero_linear_B0_coefficient": "96*(-1)^x0/25 times gamma_1 lambda^3",
        "complete_cubic_monomial_counts_all_four_outputs": cubic_counts,
        "both_original_seam_endpoints_retained": True,
        "fieldwise_quadratic_clover_factorization": False,
        "physical_haar_integral_evaluated": False,
        "integrated_signed_margin_proved": False,
    }, sort_keys=True))


if __name__ == '__main__':
    main()
