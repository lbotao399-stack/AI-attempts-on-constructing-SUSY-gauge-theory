#!/usr/bin/env python3
"""Exact full-Fock checks of the canonical electric connection identity.

This is finite CAR algebra, not a physical-volume or representation cutoff.
The proof for the full original Fock space is in the companion note.
"""

import itertools
import sympy as s


def annihilator(n, j):
    out = s.zeros(2**n)
    for mask in range(2**n):
        if mask & (1 << j):
            out[mask ^ (1 << j), mask] = (-1) ** (mask & ((1 << j) - 1)).bit_count()
    return out


def exterior(matrix):
    n = matrix.rows
    subsets = [tuple(j for j in range(n) if mask & (1 << j)) for mask in range(2**n)]
    out = s.zeros(2**n)
    for i, left in enumerate(subsets):
        for j, right in enumerate(subsets):
            if len(left) == len(right):
                out[i, j] = matrix.extract(left, right).det()
    return out


def number(matrix, operators):
    out = s.zeros(operators[0].rows)
    for i, j in itertools.product(range(len(operators)), repeat=2):
        out += matrix[i, j] * operators[i].H * operators[j]
    return out


def pair(matrix, operators):
    out = s.zeros(operators[0].rows)
    for i, j in itertools.product(range(len(operators)), repeat=2):
        out += matrix[i, j] * operators[i] * operators[j] / 2
    return out


checks = 0


def equal(left, right):
    global checks
    difference = left - right
    assert all(s.cancel(entry) == 0 for entry in difference), difference
    checks += 1


n = 3
operators = [annihilator(n, j) for j in range(n)]
identity = s.eye(2**n)
for i, j in itertools.product(range(n), repeat=2):
    equal(operators[i] * operators[j] + operators[j] * operators[i], s.zeros(2**n))
    equal(operators[i] * operators[j].H + operators[j].H * operators[i], identity if i == j else s.zeros(2**n))

parameter = s.symbols("parameter", real=True)
root = s.diag(2, 3, 4)
root_derivative = s.Matrix([[1, 2, -1], [2, -1, 3], [-1, 3, 2]])
root_path = root + parameter * root_derivative
pairing = s.Matrix([[0, 1 + s.I, -2], [-1 - s.I, 0, 3 * s.I], [2, -3 * s.I, 0]])
pairing_derivative = s.Matrix([[0, -2 * s.I, 1], [2 * s.I, 0, 2 + s.I], [-1, -2 - s.I, 0]])
pairing_path = pairing + parameter * pairing_derivative
pairing_factor_path = identity - pair(pairing_path, operators)
# All eight states and all exterior powers are retained. With three modes,
# the square of an annihilation quadratic is identically zero.
equal(pair(pairing_path, operators) ** 2, s.zeros(2**n))
factor_path = root_path.det() * pairing_factor_path * exterior(root_path.inv())
factor = factor_path.subs(parameter, 0)
factor_derivative = factor_path.diff(parameter).subs(parameter, 0)
factor_inverse = factor.inv()
density = factor * factor.H
density_derivative = factor_derivative * factor.H + factor * factor_derivative.H
score = factor_inverse * factor_derivative
hermitian_score = score + score.H
connection = (score - score.H) / 2
inverse_root_derivative = -root.inv() * root_derivative * root.inv()
number_coefficient = root * inverse_root_derivative
matrix_derivative = root * root_derivative + root_derivative * root
explicit_score = (s.trace(root.inv()**2 * matrix_derivative) / 2) * identity
explicit_score += number(number_coefficient, operators)
explicit_score -= pair(root.inv().T * pairing_derivative * root.inv(), operators)
equal(score, explicit_score)
equal(hermitian_score, factor_inverse * density_derivative * factor_inverse.H)
equal(connection.H, -connection)
assert s.trace((number_coefficient - number_coefficient.H) / 2) == 0
checks += 1
equal(root * number_coefficient + number_coefficient * root, -matrix_derivative * root.inv())

for operator in operators:
    elementary = factor_inverse * operator * factor
    elementary_derivative = -score * elementary + elementary * score
    raw = operator * density
    raw_derivative = operator * density_derivative
    # Coefficient of the Haar derivative D in the balanced electric source.
    equal(2 * factor_inverse * raw * factor_inverse.H, 2 * elementary)
    # Multiplication coefficient after D hits the right density factor.
    balanced_constant = factor_inverse * raw_derivative * factor_inverse.H - 2 * elementary * score.H
    equal(balanced_constant, 2 * elementary * connection)
    equal(elementary_derivative + connection * elementary - elementary * connection,
          -(hermitian_score * elementary - elementary * hermitian_score) / 2)
    # The original creator order has the derivative on its left.
    creator = elementary.H
    creator_derivative = elementary_derivative.H
    raw_creator = density * operator.H
    raw_creator_derivative = density_derivative * operator.H
    equal(2 * factor_inverse * raw_creator * factor_inverse.H, 2 * creator)
    balanced_creator_constant = factor_inverse * raw_creator_derivative * factor_inverse.H - 2 * creator * score.H
    equal(balanced_creator_constant, 2 * creator_derivative + 2 * connection * creator)
    # A scalar Wilson-weight score cancels from the complete connection.
    weighted_score = score + 7 * identity
    equal((weighted_score - weighted_score.H) / 2, connection)
    equal(factor_inverse * (raw_derivative + 14 * raw) * factor_inverse.H - 2 * elementary * weighted_score.H,
          2 * elementary * connection)

# Exact differentiated-cubic fixture: connection transport cannot replace
# the Hermitian raw-density mark by the derivative of a normalized row.
for scalar in (s.Rational(4), s.Rational(1, 4)):
    elementary = operators[0] / s.sqrt(scalar)
    pair_operator = operators[1] * operators[2]
    score = -pair_operator / scalar
    hermitian_score = score + score.H
    connection = (score - score.H) / 2
    equal(connection * elementary, elementary * connection)
    equal(hermitian_score * elementary, elementary * hermitian_score)
    cubic = (-operators[0] * operators[1] * operators[2]
             + operators[0] * operators[1].H * operators[2].H) / scalar**s.Rational(3, 2)
    equal(elementary * hermitian_score, cubic)
    assert cubic != s.zeros(2**n)
    checks += 1

print(f"PASS: {checks} exact full-Fock identities; all eight states, every elementary row and both source orders retained.")
