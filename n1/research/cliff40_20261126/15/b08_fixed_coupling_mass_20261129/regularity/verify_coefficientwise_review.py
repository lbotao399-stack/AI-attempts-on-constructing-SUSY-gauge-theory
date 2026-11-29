#!/usr/bin/env python3
"""Independent exact coefficient controls on the complete three-mode Fock space.

This finite algebra control does not evaluate a Wilson physical integral.
All eight states, all exterior degrees, and every mass coefficient are kept.
"""

# Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
# /root/fixed_regularity_31. Input: PR209 aad702ebd2ead6444967c0ba198f9ce6bb843c8b.

import json

import sympy as sp


def positive_semidefinite(matrix):
    """Exact rational Schur-complement criterion, including singular pivots."""
    matrix = sp.Matrix(matrix)
    assert matrix == matrix.T
    while matrix.rows:
        diagonal = [matrix[i, i] for i in range(matrix.rows)]
        assert all(value >= 0 for value in diagonal)
        nonzero = [i for i, value in enumerate(diagonal) if value > 0]
        if not nonzero:
            assert matrix == sp.zeros(matrix.rows)
            return
        pivot = nonzero[0]
        remaining = [i for i in range(matrix.rows) if i != pivot]
        column = matrix.extract(remaining, [pivot])
        matrix = matrix.extract(remaining, remaining) - column * column.T / matrix[pivot, pivot]


def operator_bound(matrix, bound):
    positive_semidefinite(bound**2 * sp.eye(matrix.rows) - matrix.T * matrix)


def annihilator(index):
    result = sp.zeros(8)
    for state in range(8):
        if state & (1 << index):
            sign = (-1) ** ((state & ((1 << index) - 1)).bit_count())
            result[state ^ (1 << index), state] = sign
    return result


def pairing(skew, annihilators):
    result = sp.zeros(8)
    for i in range(3):
        for j in range(i + 1, 3):
            result += skew[i, j] * annihilators[i] * annihilators[j]
    return result


def complementary_exterior(matrix):
    result = sp.zeros(8)
    for left in range(8):
        occupied_left = [i for i in range(3) if left & (1 << i)]
        unoccupied_left = [i for i in range(3) if not left & (1 << i)]
        for right in range(8):
            occupied_right = [i for i in range(3) if right & (1 << i)]
            if len(occupied_left) != len(occupied_right):
                continue
            unoccupied_right = [i for i in range(3) if not right & (1 << i)]
            result[left, right] = (
                (-1) ** (sum(occupied_left) + sum(occupied_right))
                * matrix.extract(unoccupied_right, unoccupied_left).det()
            )
    return result


def matrix_coefficients(matrix, variable, degree):
    return [matrix.applyfunc(lambda value: sp.expand(value).coeff(variable, k))
            for k in range(degree + 1)]


def multiply_polynomials(left, right):
    result = [sp.zeros(8) for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def main():
    mass_shift, gauge_shift = sp.symbols("mass_shift gauge_shift", real=True)
    radius = sp.symbols("radius", nonnegative=True)
    # A radial polynomial majorant alone does not imply coefficientwise bounds.
    assert sp.expand((1 + radius)**2 - 4 * radius - (radius - 1)**2) == 0
    assert sp.Poly(4 * mass_shift, mass_shift).coeff_monomial(mass_shift) > sp.binomial(2, 1)
    annihilators = [annihilator(i) for i in range(3)]
    for i in range(3):
        for j in range(3):
            assert annihilators[i] * annihilators[j].T + annihilators[j].T * annihilators[i] == (sp.eye(8) if i == j else sp.zeros(8))
            assert annihilators[i] * annihilators[j] + annihilators[j] * annihilators[i] == sp.zeros(8)

    spatial = sp.diag(1, 4, 9)
    left_row = sp.Matrix([1, 2, 0])
    right_row = sp.Matrix([1, 0, 3])
    variation = left_row * right_row.T
    assert (left_row.dot(left_row)) * (right_row.dot(right_row)) == 50 < 8**2
    spatial_inverse_sqrt = sp.diag(1, sp.Rational(1, 2), sp.Rational(1, 3))
    assert (spatial_inverse_sqrt * left_row).dot(spatial_inverse_sqrt * left_row) == 2
    assert (spatial_inverse_sqrt * right_row).dot(spatial_inverse_sqrt * right_row) == 2
    skew = sp.Matrix([[0, sp.Rational(1, 2), sp.Rational(1, 3)],
                      [-sp.Rational(1, 2), 0, -sp.Rational(1, 4)],
                      [-sp.Rational(1, 3), sp.Rational(1, 4), 0]])
    skew_variation = sp.Matrix([[0, sp.Rational(1, 4), -sp.Rational(1, 3)],
                                [-sp.Rational(1, 4), 0, sp.Rational(2, 5)],
                                [sp.Rational(1, 3), -sp.Rational(2, 5), 0]])
    assert 4 * sum(skew_variation[i, j]**2 for i in range(3) for j in range(i + 1, 3)) < 8**2
    pairing_base = pairing(skew, annihilators)
    pairing_derivative = pairing(skew_variation, annihilators)
    assert pairing_base**2 == sp.zeros(8)
    assert pairing_derivative**2 == sp.zeros(8)
    assert pairing_base * pairing_derivative == sp.zeros(8)
    assert pairing_derivative * pairing_base == sp.zeros(8)
    E = sp.eye(8) - pairing_base
    dE = -pairing_derivative
    inverse_E = sp.eye(8) + pairing_base
    assert inverse_E * E == sp.eye(8)

    full_body = complementary_exterior(spatial + mass_shift * sp.eye(3) + gauge_shift * variation)
    body = full_body.subs(gauge_shift, 0)
    body_derivative = full_body.diff(gauge_shift).subs(gauge_shift, 0)
    body_coefficients = matrix_coefficients(body, mass_shift, 3)
    body_derivative_coefficients = matrix_coefficients(body_derivative, mass_shift, 3)
    base_body = body_coefficients[0]
    inverse_sqrt_body = sp.diag(*[1 / sp.sqrt(base_body[i, i]) for i in range(8)])
    assert all(value.is_Rational for value in inverse_sqrt_body)
    inverse_L = inverse_sqrt_body * inverse_E

    density_coefficients = [E * coefficient * E.T for coefficient in body_coefficients]
    gauge_density_coefficients = []
    for k in range(4):
        balanced = inverse_sqrt_body * body_coefficients[k] * inverse_sqrt_body
        positive_semidefinite(balanced)
        positive_semidefinite(sp.binomial(3, k) * sp.eye(8) - balanced)
        middle = inverse_sqrt_body * body_derivative_coefficients[k] * inverse_sqrt_body
        operator_bound(middle, 2 * sp.binomial(2, k))
        left = inverse_L * dE * body_coefficients[k] * E.T * inverse_L.T
        right = inverse_L * E * body_coefficients[k] * dE.T * inverse_L.T
        operator_bound(left, 4 * sp.binomial(3, k))
        operator_bound(right, 4 * sp.binomial(3, k))
        differentiated = dE * body_coefficients[k] * E.T + E * body_derivative_coefficients[k] * E.T + E * body_coefficients[k] * dE.T
        gauge_density_coefficients.append(differentiated)
        assert inverse_L * differentiated * inverse_L.T == left + middle + right
        operator_bound(inverse_L * differentiated * inverse_L.T, 16 * sp.binomial(3, k))
    assert body_derivative_coefficients[3] == sp.zeros(8)
    assert density_coefficients[0] * density_coefficients[1] != density_coefficients[1] * density_coefficients[0]
    direct_density = (E + gauge_shift * dE) * full_body * (E + gauge_shift * dE).T
    direct_coefficients = matrix_coefficients(direct_density.diff(gauge_shift).subs(gauge_shift, 0), mass_shift, 3)
    assert direct_coefficients == gauge_density_coefficients

    # Both source insertions replace a density position: four positions total.
    current_coefficients = [annihilators[0] * coefficient + coefficient * annihilators[0].T
                            for coefficient in density_coefficients]
    for k, coefficient in enumerate(current_coefficients):
        operator_bound(inverse_L * coefficient * inverse_L.T, 2 * sp.binomial(3, k))
    full_trace_coefficients = [sp.eye(8)]
    for factor in (current_coefficients, density_coefficients, current_coefficients, density_coefficients):
        full_trace_coefficients = multiply_polynomials(full_trace_coefficients, factor)
    partition = sp.trace(density_coefficients[0]**4)
    assert partition > 0
    trace_coefficients = [sp.trace(matrix) for matrix in full_trace_coefficients]
    assert any(value != 0 for value in trace_coefficients)
    assert len(trace_coefficients) == 13
    for k, coefficient in enumerate(trace_coefficients):
        assert abs(coefficient) <= 4 * partition * sp.binomial(12, k)
    for k in range(25):
        assert sum(sp.binomial(12, j) * sp.binomial(12, k - j) for j in range(13)) == sp.binomial(24, k)
    assert 2 * (2**22)**2 == 2**45

    print(json.dumps({
        "passed": True,
        "exact_review_control_groups": 2,
        "groups": [
            "complete eight-state coefficient bounds and both gauge-pairing endpoints",
            "noncommuting four-position current trace and complete two-history convolution"
        ],
        "fock_states_retained": 8,
        "one_density_coefficient_orders": [0, 1, 2, 3],
        "four_position_coefficient_orders": list(range(13)),
        "auxiliary_algebra_only": True,
        "physical_endpoint_integrals_evaluated": 0,
        "sympy": sp.__version__,
        "claimed_completion_credit": "0"
    }, indent=2))


if __name__ == "__main__":
    main()
