#!/usr/bin/env python3
"""Exact finite exterior-algebra checks for the regulated Ward source formula.

These calculations check signs, conditional Gaussian transport, source saturation,
and frame terms. They do not prove the analytic fixed-cutoff heat estimates or
any continuum limit. All four fine and all four site Grassmann coordinates are
retained, and the independent fine covariance is kept in every source degree.
"""

from itertools import combinations
import json

import sympy as s


class Grass:
    def __init__(self, terms=None):
        self.terms = {k: s.cancel(v) for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def scalar(value):
        return Grass({0: s.sympify(value)})

    @staticmethod
    def generator(index):
        return Grass({1 << index: s.Integer(1)})

    def __add__(self, other):
        if not isinstance(other, Grass):
            other = Grass.scalar(other)
        result = dict(self.terms)
        for mask, value in other.terms.items():
            result[mask] = result.get(mask, 0) + value
        return Grass(result)

    __radd__ = __add__

    def __neg__(self):
        return Grass({mask: -value for mask, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Grass):
            return Grass({mask: value * other for mask, value in self.terms.items()})
        result = {}
        for left, x in self.terms.items():
            for right, y in other.terms.items():
                if left & right:
                    continue
                inversions = sum(
                    (right & ((1 << i) - 1)).bit_count()
                    for i in range(4)
                    if left & (1 << i)
                )
                mask = left | right
                result[mask] = result.get(mask, 0) + (-1) ** inversions * x * y
        return Grass(result)

    __rmul__ = __mul__

    def derivative(self, index):
        result = {}
        for mask, value in self.terms.items():
            if mask & (1 << index):
                sign = (-1) ** (mask & ((1 << index) - 1)).bit_count()
                result[mask ^ (1 << index)] = sign * value
        return Grass(result)

    def top(self):
        return self.terms.get(15, s.Integer(0))


def assert_zero(value):
    if isinstance(value, Grass):
        assert all(s.cancel(x) == 0 for x in value.terms.values()), value.terms
    else:
        assert s.cancel(value) == 0, value


chi = [Grass.generator(i) for i in range(4)]
identity = s.eye(4)
zero_matrix = s.zeros(4)
charge = s.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]])
dirac_direction = s.diag(s.Matrix([[0, 1], [-1, 0]]), s.Matrix([[0, -1], [1, 0]]))
row_change = s.Matrix([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]])


def pf4(matrix):
    assert matrix + matrix.T == zero_matrix
    return s.cancel(matrix[0, 1] * matrix[2, 3] - matrix[0, 2] * matrix[1, 3] + matrix[0, 3] * matrix[1, 2])


def row_polynomial(row):
    return sum((row[i] * chi[i] for i in range(4)), Grass())


def quadratic(matrix):
    return sum((matrix[i, j] * chi[i] * chi[j] for i in range(4) for j in range(4)), Grass()) * s.Rational(1, 2)


def gaussian(matrix):
    exponent = -quadratic(matrix)
    return Grass.scalar(1) + exponent + exponent * exponent * s.Rational(1, 2)


def direct(rows, matrix):
    product = Grass.scalar(1)
    for row in rows:
        product = product * row_polynomial(row)
    return s.cancel((gaussian(charge * matrix) * product).top() / pf4(charge))


def direct_derivative(rows, row_derivatives, matrix, matrix_derivative):
    product = Grass.scalar(1)
    product_derivative = Grass()
    for row, derivative in zip(rows, row_derivatives):
        product_derivative = product_derivative * row_polynomial(row) + product * row_polynomial(derivative)
        product = product * row_polynomial(row)
    density = gaussian(charge * matrix)
    return s.cancel((density * (product_derivative - quadratic(charge * matrix_derivative) * product)).top() / pf4(charge))


def wick_jet(rows, row_derivatives, mean, mean_derivative, covariance, covariance_derivative):
    """Return the full conditional Wick polynomial and its even derivative."""
    if not rows:
        return Grass.scalar(1), Grass()
    first_mean = row_polynomial(rows[0] * mean)
    first_mean_derivative = row_polynomial(row_derivatives[0] * mean + rows[0] * mean_derivative)
    rest, rest_derivative = wick_jet(rows[1:], row_derivatives[1:], mean, mean_derivative, covariance, covariance_derivative)
    result = first_mean * rest
    derivative = first_mean_derivative * rest + first_mean * rest_derivative
    for j in range(1, len(rows)):
        pair = (rows[0] * covariance * rows[j].T)[0]
        pair_derivative = (row_derivatives[0] * covariance * rows[j].T + rows[0] * covariance_derivative * rows[j].T + rows[0] * covariance * row_derivatives[j].T)[0]
        remaining = rows[1:j] + rows[j + 1 :]
        remaining_derivatives = row_derivatives[1:j] + row_derivatives[j + 1 :]
        term, term_derivative = wick_jet(remaining, remaining_derivatives, mean, mean_derivative, covariance, covariance_derivative)
        result = result + (-1) ** (j - 1) * pair * term
        derivative = derivative + (-1) ** (j - 1) * (pair_derivative * term + pair * term_derivative)
    return result, derivative


def data(t, mass):
    b = 1 + t / 5
    bp = s.Rational(1, 5)
    physical = mass * identity + t * dirac_direction
    lifted = physical + 2 * b * b * identity
    inverse = lifted.inv()
    inverse_derivative = -inverse * (dirac_direction + 4 * b * bp * identity) * inverse
    site = 2 * identity - 4 * b * b * inverse
    site_derivative = -8 * b * bp * inverse - 4 * b * b * inverse_derivative
    mean = 2 * b * inverse
    mean_derivative = 2 * bp * inverse + 2 * b * inverse_derivative
    covariance = inverse * charge.inv()
    covariance_derivative = inverse_derivative * charge.inv()
    fine_weight = pf4(charge * lifted) / pf4(charge)
    fine_weight_derivative = s.cancel(fine_weight * s.trace(inverse * (dirac_direction + 4 * b * bp * identity)) / 2)
    prefactor = fine_weight / pf4(2 * charge)
    source_rows = identity + t * row_change
    collar = (1 - t * t) ** 2
    collar_derivative = -4 * t * (1 - t * t)
    tangent_row = collar * b * s.Matrix([[1, 2 + t, -1, t]])
    tangent_row_derivative = (collar_derivative * b + collar * bp) * s.Matrix([[1, 2 + t, -1, t]]) + collar * b * s.Matrix([[0, 1, 0, 1]])
    return locals()


def conditional(rows, d):
    zero_rows = [s.zeros(1, 4) for _ in rows]
    value, _ = wick_jet(rows, zero_rows, d['mean'], zero_matrix, d['covariance'], zero_matrix)
    return s.cancel(d['prefactor'] * (gaussian(charge * d['site']) * value).top())


counts = {'full_source_factorizations': 0, 'conditional_haar_derivatives': 0, 'fermion_translation_identities': 0, 'frame_transport_checks': 0}
missing_covariance_witness = None
missing_mass_witness = None
kernel_derivative_witness = None

for t, mass in [(s.Rational(1, 5), s.Rational(2, 7)), (-s.Rational(1, 4), s.Rational(1, 3)), (s.Integer(0), s.Rational(1, 2)), (s.Integer(0), s.Integer(0)), (s.Rational(1, 4), s.Integer(0))]:
    d = data(t, mass)
    density = gaussian(charge * d['site'])
    for degree in range(5):
        for subset in combinations(range(4), degree):
            rows = [d['source_rows'][i, :] for i in subset]
            row_derivatives = [row_change[i, :] for i in subset]
            assert_zero(conditional(rows, d) - direct(rows, d['physical']))
            counts['full_source_factorizations'] += 1

            extended_rows = [d['tangent_row']] + rows
            extended_derivatives = [d['tangent_row_derivative']] + row_derivatives
            value, full_derivative = wick_jet(extended_rows, extended_derivatives, d['mean'], d['mean_derivative'], d['covariance'], d['covariance_derivative'])
            _, transport = wick_jet(extended_rows, [s.zeros(1, 4) for _ in extended_rows], d['mean'], d['mean_derivative'], d['covariance'], d['covariance_derivative'])
            row_variation = wick_jet([d['tangent_row_derivative']] + rows, [s.zeros(1, 4) for _ in extended_rows], d['mean'], zero_matrix, d['covariance'], zero_matrix)[0]
            for j in range(degree):
                changed = list(rows)
                changed[j] = row_derivatives[j]
                row_variation = row_variation + wick_jet([d['tangent_row']] + changed, [s.zeros(1, 4) for _ in extended_rows], d['mean'], zero_matrix, d['covariance'], zero_matrix)[0]
            assert_zero(full_derivative - row_variation - transport)
            differentiated = d['prefactor'] * (density * ((d['fine_weight_derivative'] / d['fine_weight']) * value - quadratic(charge * d['site_derivative']) * value + full_derivative)).top()
            assert_zero(differentiated - direct_derivative(extended_rows, extended_derivatives, d['physical'], dirac_direction))
            counts['conditional_haar_derivatives'] += 1

            for spin_index in range(4):
                shift = (1 + t) * identity[:, spin_index]
                translated = 0
                for j in range(degree):
                    translated += (-1) ** j * (rows[j] * shift)[0] * conditional(rows[:j] + rows[j + 1 :], d)
                action_row = shift.T * charge * d['physical']
                assert_zero(translated - conditional([action_row] + rows, d))
                counts['fermion_translation_identities'] += 1
                if mass != 0:
                    missing = s.cancel(conditional([action_row] + rows, d) - conditional([shift.T * charge * (t * dirac_direction)] + rows, d))
                    if missing != 0 and missing_mass_witness is None:
                        missing_mass_witness = str(missing)

            if degree == 1:
                remainder = wick_jet(rows, [s.zeros(1, 4)], d['mean'], zero_matrix, d['covariance'], zero_matrix)[0]
                mean_only = row_polynomial(d['tangent_row'] * d['mean']) * remainder
                error = s.cancel(d['prefactor'] * (density * (value - mean_only)).top())
                if error != 0 and missing_covariance_witness is None:
                    missing_covariance_witness = str(error)

    # Pure frame motion: transport kernels, all physical rows, and the tangent row.
    gamma = charge
    frame_rows = [d['tangent_row'], d['source_rows'][0, :], d['source_rows'][2, :]]
    frame_derivatives = [-row * gamma for row in frame_rows]
    _, frame_variation = wick_jet(frame_rows, frame_derivatives, d['mean'], gamma * d['mean'], d['covariance'], gamma * d['covariance'] + d['covariance'] * gamma.T)
    assert_zero(frame_variation)
    counts['frame_transport_checks'] += 1

    if t == 0 and mass == 0:
        assert_zero(direct([], d['physical']))
        assert_zero(direct([identity[0, :], identity[1, :]], d['physical']))
        assert conditional([identity[i, :] for i in range(4)], d) == -1
        for i, j in combinations(range(4), 2):
            derivative = direct_derivative([identity[i, :], identity[j, :]], [s.zeros(1, 4), s.zeros(1, 4)], d['physical'], dirac_direction)
            if derivative != 0:
                kernel_derivative_witness = {'source_slots': [i, j], 'derivative': str(derivative)}
                break

# Odd multiple of a horizontal even vector: trace zero does not remove its
# complete divergence when the gauge coefficient depends on the fermions.
vector = row_polynomial(s.Matrix([[1, 2, 3, 4]]))
gamma = charge
fermion_divergence = sum(((-vector * row_polynomial(gamma[i, :])).derivative(i) for i in range(4)), Grass())
expected = -row_polynomial(s.Matrix([[1, 2, 3, 4]]) * gamma)
assert_zero(fermion_divergence - expected)
assert expected.terms
assert s.trace(gamma) == 0

# Two left-coupled external sources followed by two physical field symbols:
# the coefficient of eta_1 eta_2 is minus the ordered field product.
source_exponent = chi[0] * chi[2] + chi[1] * chi[3]
source_exponential = Grass.scalar(1) + source_exponent + source_exponent * source_exponent * s.Rational(1, 2)
assert source_exponential.top() == -1

assert missing_covariance_witness is not None
assert missing_mass_witness is not None
assert kernel_derivative_witness is not None

print(json.dumps({
    'result': 'pass',
    'exact_checks': counts,
    'zero_pfaffian_four_source_coefficient': '-1',
    'vanishing_two_source_nonzero_derivative': kernel_derivative_witness,
    'error_when_conditional_fine_covariance_is_dropped': missing_covariance_witness,
    'error_when_positive_mass_term_is_dropped': missing_mass_witness,
    'trace_zero_frame_motion_has_nonzero_odd_coefficient_divergence': {str(mask): str(value) for mask, value in expected.terms.items()},
    'left_source_two_field_coefficient': '-1',
    'scope': 'Exact rational finite exterior identities; no analytic continuum claim.'
}, indent=2))
