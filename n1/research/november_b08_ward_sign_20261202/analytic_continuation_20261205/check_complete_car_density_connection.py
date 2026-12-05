#!/usr/bin/env python3
"""Exact complete six-mode replay; no interacting integral is approximated."""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


assertions = 0


def require(condition: bool, label: str) -> None:
    global assertions
    if not condition:
        raise AssertionError(label)
    assertions += 1


def full_matrix(value: sp.MatrixBase) -> DomainMatrix:
    return DomainMatrix.from_Matrix(value).convert_to(QQ_I)


def adjoint(value: DomainMatrix) -> DomainMatrix:
    return value.applyfunc(
        lambda entry: QQ_I.dtype(entry.x, -entry.y), QQ_I
    ).transpose()


def scale(value: DomainMatrix, coefficient) -> DomainMatrix:
    return value.mul(QQ_I.convert(coefficient))


def equal(left: DomainMatrix, right: DomainMatrix, label: str) -> None:
    require((left - right).is_zero_matrix, label)


def positive_by_diagonal_dominance(value: DomainMatrix, label: str) -> None:
    equal(value, adjoint(value), label + ": Hermitian")
    entries = value.to_dod()
    for row in range(value.shape[0]):
        diagonal = entries.get(row, {}).get(row, QQ_I.zero)
        require(diagonal.y == 0, label + ": real diagonal")
        off_diagonal = sum(
            abs(entry.x) + abs(entry.y)
            for column, entry in entries.get(row, {}).items()
            if column != row
        )
        require(diagonal.x >= off_diagonal, label + ": positive row")


number_of_modes = 6
number_of_states = 1 << number_of_modes
identity = full_matrix(sp.eye(number_of_states))
zero = full_matrix(sp.zeros(number_of_states))


def annihilator(mode: int) -> DomainMatrix:
    value = sp.zeros(number_of_states)
    for occupied in range(number_of_states):
        if occupied & (1 << mode):
            value[occupied ^ (1 << mode), occupied] = (
                -1 if (occupied & ((1 << mode) - 1)).bit_count() % 2 else 1
            )
    return full_matrix(value)


annihilators = [annihilator(mode) for mode in range(number_of_modes)]
creators = [adjoint(value) for value in annihilators]
for first in range(number_of_modes):
    for second in range(number_of_modes):
        equal(
            annihilators[first] * creators[second]
            + creators[second] * annihilators[first],
            identity if first == second else zero,
            "complete canonical anticommutator",
        )
        equal(
            annihilators[first] * annihilators[second]
            + annihilators[second] * annihilators[first],
            zero,
            "complete annihilator anticommutator",
        )


def number_operator(coefficient: sp.MatrixBase) -> DomainMatrix:
    value = zero
    for first, second in itertools.product(range(number_of_modes), repeat=2):
        if coefficient[first, second]:
            value += scale(
                creators[first] * annihilators[second], coefficient[first, second]
            )
    return value


def annihilation_pair(coefficient: sp.MatrixBase) -> DomainMatrix:
    require(coefficient.T == -coefficient, "complete skew pairing coefficient")
    value = zero
    for first in range(number_of_modes):
        for second in range(first + 1, number_of_modes):
            if coefficient[first, second]:
                value += scale(
                    annihilators[first] * annihilators[second],
                    coefficient[first, second],
                )
    return value


def nilpotent_exponential(value: DomainMatrix) -> DomainMatrix:
    result = identity
    power = identity
    for degree in range(1, number_of_modes // 2 + 1):
        power = power * value
        result += scale(power, sp.Rational(1, sp.factorial(degree)))
    require((power * value).is_zero_matrix, "full pairing exponential terminates")
    return result


occupations = [
    [mode for mode in range(number_of_modes) if state & (1 << mode)]
    for state in range(number_of_states)
]
complements = [
    [mode for mode in range(number_of_modes) if not state & (1 << mode)]
    for state in range(number_of_states)
]


def exterior_operator(coefficient: sp.MatrixBase) -> DomainMatrix:
    value = sp.zeros(number_of_states)
    for row, column in itertools.product(range(number_of_states), repeat=2):
        if len(occupations[row]) == len(occupations[column]):
            value[row, column] = coefficient.extract(
                occupations[row], occupations[column]
            ).det()
    return full_matrix(value)


def determinant_tangent(value: sp.MatrixBase, tangent: sp.MatrixBase):
    result = sp.S.Zero
    for column in range(value.cols):
        replaced = sp.MutableDenseMatrix(value)
        replaced[:, column] = tangent[:, column]
        result += replaced.det()
    return result


def complete_middle_and_tangent(
    coefficient: sp.MatrixBase, tangent: sp.MatrixBase
) -> tuple[DomainMatrix, DomainMatrix]:
    """Complementary minors directly differentiate det(B) Gamma(B^-1)."""
    value = sp.zeros(number_of_states)
    derivative = sp.zeros(number_of_states)
    for row, column in itertools.product(range(number_of_states), repeat=2):
        if len(occupations[row]) != len(occupations[column]):
            continue
        sign = (-1) ** (sum(occupations[row]) + sum(occupations[column]))
        minor = coefficient.extract(complements[column], complements[row])
        minor_tangent = tangent.extract(complements[column], complements[row])
        value[row, column] = sign * minor.det()
        derivative[row, column] = sign * determinant_tangent(minor, minor_tangent)
    return full_matrix(value), full_matrix(derivative)


reflection_vector = sp.Matrix([1, 2, 2])
orthogonal = sp.eye(3) - sp.Rational(2, 9) * reflection_vector * reflection_vector.T
require(orthogonal.T * orthogonal == sp.eye(3), "full non-diagonal real colour frame")
root_eigenvalues = [sp.Rational(1), sp.Rational(3, 2), sp.Rational(2)]
number_colour = orthogonal * sp.diag(*[x * x for x in root_eigenvalues]) * orthogonal.T
inverse_root_colour = orthogonal * sp.diag(*[1 / x for x in root_eigenvalues]) * orthogonal.T
root_colour = orthogonal * sp.diag(*root_eigenvalues) * orthogonal.T
number_tangent_in_frame = sp.Matrix([
    [0, sp.Rational(1, 8), 0],
    [sp.Rational(1, 8), 0, 0],
    [0, 0, sp.Rational(1, 16)],
])
number_tangent_colour = orthogonal * number_tangent_in_frame * orthogonal.T
inverse_root_tangent_in_frame = sp.zeros(3)
for row, column in itertools.product(range(3), repeat=2):
    inverse_root_tangent_in_frame[row, column] = -number_tangent_in_frame[row, column] / (
        root_eigenvalues[row] * root_eigenvalues[column]
        * (root_eigenvalues[row] + root_eigenvalues[column])
    )
inverse_root_tangent_colour = orthogonal * inverse_root_tangent_in_frame * orthogonal.T
number_matrix = sp.kronecker_product(sp.eye(2), number_colour)
number_tangent = sp.kronecker_product(sp.eye(2), number_tangent_colour)
inverse_root = sp.kronecker_product(sp.eye(2), inverse_root_colour)
root = sp.kronecker_product(sp.eye(2), root_colour)
inverse_root_tangent = sp.kronecker_product(sp.eye(2), inverse_root_tangent_colour)
require(number_matrix * number_tangent != number_tangent * number_matrix,
        "noncommuting full number tangent")
require(inverse_root * number_matrix * inverse_root == sp.eye(number_of_modes),
        "full inverse square root")
require(
    inverse_root_tangent * number_matrix * inverse_root
    + inverse_root * number_tangent * inverse_root
    + inverse_root * number_matrix * inverse_root_tangent == sp.zeros(number_of_modes),
    "noncommuting inverse-square-root derivative",
)
require(all(sp.Rational(1, 2) <= x * x <= sp.Rational(13, 2)
            for x in root_eigenvalues), "original endpoint number interval")
require(2 * (sp.Rational(1, 8) + sp.Rational(1, 8) + sp.Rational(1, 16)) <= 8,
        "complete number tangent trace-norm budget")

pairing = sp.zeros(number_of_modes)
pairing_tangent = sp.zeros(number_of_modes)
for row, column, entry in (
    (0, 1, sp.Rational(1, 6)),
    (2, 5, sp.I / 7),
    (3, 4, (1 + sp.I) / 10),
    (1, 3, sp.Rational(1, 12)),
):
    pairing[row, column] = entry
    pairing[column, row] = -entry
for row, column, entry in (
    (0, 5, (1 - sp.I) / 24),
    (1, 4, sp.I / 20),
    (2, 3, sp.Rational(1, 16)),
):
    pairing_tangent[row, column] = entry
    pairing_tangent[column, row] = -entry
require(number_matrix * pairing != pairing * number_matrix,
        "noncommuting complete number and pairing matrices")
require(sum(abs(sp.re(value)) + abs(sp.im(value)) for value in pairing_tangent) <= 8,
        "complete pairing tangent trace-norm upper budget")

pair_operator = annihilation_pair(pairing)
pair_tangent_operator = annihilation_pair(pairing_tangent)
annihilation_exponential = nilpotent_exponential(scale(pair_operator, -1))
inverse_annihilation_exponential = nilpotent_exponential(pair_operator)
exterior_inverse_root = exterior_operator(inverse_root)
exterior_root = exterior_operator(root)
determinant_root = number_colour.det()
factor = scale(annihilation_exponential * exterior_inverse_root, determinant_root)
inverse_factor = scale(exterior_root * inverse_annihilation_exponential, 1 / determinant_root)
equal(inverse_factor * factor, identity, "entire canonical factor inverse")
equal(factor * inverse_factor, identity, "entire canonical factor reverse inverse")

middle, middle_tangent = complete_middle_and_tangent(number_matrix, number_tangent)
equal(middle, scale(exterior_operator(number_matrix.inv()), number_matrix.det()),
      "complete complementary-minor density")
density = annihilation_exponential * middle * adjoint(annihilation_exponential)
exponential_tangent = scale(pair_tangent_operator * annihilation_exponential, -1)
density_tangent = (
    exponential_tangent * middle * adjoint(annihilation_exponential)
    + annihilation_exponential * middle_tangent * adjoint(annihilation_exponential)
    + annihilation_exponential * middle * adjoint(exponential_tangent)
)
equal(density, factor * adjoint(factor), "complete original Gaussian factorization")

factor_connection = (
    scale(identity, sp.trace(number_matrix.inv() * number_tangent) / 2)
    + number_operator(root * inverse_root_tangent)
    - annihilation_pair(inverse_root.T * pairing_tangent * inverse_root)
)
equal(density_tangent,
      factor * (factor_connection + adjoint(factor_connection)) * adjoint(factor),
      "direct complementary-minor derivative versus full factor connection")
skew_connection = scale(factor_connection - adjoint(factor_connection), sp.Rational(1, 2))
positive_by_diagonal_dominance(scale(identity, 64) - adjoint(skew_connection) * skew_connection,
                               "inherited full connection norm eight")
positive_by_diagonal_dominance(scale(identity, 576) - adjoint(factor_connection) * factor_connection,
                               "complete factor connection norm twenty-four")

epsilon = sp.Matrix([[0, 1], [-1, 0]])
pauli = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.Matrix([[1, 0], [0, -1]])]
magnetic_clifford = [sp.diag(sp.I * pauli[2], sp.I * pauli[2]),
                     sp.diag(-sp.I * pauli[1], -sp.I * pauli[1]),
                     sp.diag(sp.I * pauli[0], sp.I * pauli[0])]
curvatures = [sp.Matrix([sp.Rational(1, 3), sp.Rational(2, 3), 0]),
              sp.Matrix([0, sp.Rational(1, 4), sp.Rational(1, 2)]),
              sp.Matrix([sp.Rational(2, 5), 0, sp.Rational(1, 5)])]


def balanced_spinor(coefficient: sp.MatrixBase) -> list[list[DomainMatrix]]:
    transformed = [
        sum((scale(annihilators[column], coefficient[row, column])
             for column in range(number_of_modes)), zero)
        for row in range(number_of_modes)
    ]
    result = [[zero for _ in range(3)] for _ in range(4)]
    for spin, colour in itertools.product(range(2), range(3)):
        result[spin + 2][colour] = transformed[3 * spin + colour]
        result[spin][colour] = sum(
            (scale(adjoint(transformed[3 * other + colour]), epsilon[spin, other])
             for other in range(2)), zero
        )
    return result


def raw_spinor(complete_density: DomainMatrix) -> list[list[DomainMatrix]]:
    result = [[zero for _ in range(3)] for _ in range(4)]
    for spin, colour in itertools.product(range(2), range(3)):
        result[spin + 2][colour] = annihilators[3 * spin + colour] * complete_density
        result[spin][colour] = sum(
            (scale(complete_density * creators[3 * other + colour], epsilon[spin, other])
             for other in range(2)), zero
        )
    return result


def magnetic_source(spinor: list[list[DomainMatrix]]) -> list[DomainMatrix]:
    result = [zero for _ in range(4)]
    for output, plane, incoming, colour in itertools.product(range(4), range(3), range(4), range(3)):
        coefficient = magnetic_clifford[plane][output, incoming] * curvatures[plane][colour]
        if coefficient:
            result[output] += scale(spinor[incoming][colour], coefficient)
    return result


source = magnetic_source(balanced_spinor(inverse_root))
source_frame_tangent = magnetic_source(balanced_spinor(inverse_root_tangent))
raw_source = magnetic_source(raw_spinor(density))
raw_source_tangent = magnetic_source(raw_spinor(density_tangent))
density_daughter = [inverse_factor * entry * adjoint(inverse_factor) for entry in raw_source_tangent]
for output in range(4):
    equal(raw_source[output], factor * source[output] * adjoint(factor),
          "both original coherent orders before magnetic contraction")
    equal(density_daughter[output],
          factor_connection * source[output] + source_frame_tangent[output]
          + source[output] * adjoint(factor_connection),
          "complete ordered differentiated-density identity")
    require(not (density_daughter[output] - source_frame_tangent[output]).is_zero_matrix,
            "full density derivative is not the frame derivative alone")


def source_square(entries: list[DomainMatrix], reversed_order: bool = False) -> DomainMatrix:
    if reversed_order:
        return sum((entry * adjoint(entry) for entry in entries), zero)
    return sum((adjoint(entry) * entry for entry in entries), zero)


car_scalar = 2 * sum((row.T * number_colour.inv() * row)[0] for row in curvatures)
frame_scalar = 2 * sum((row.T * inverse_root_tangent_colour * inverse_root_tangent_colour.T * row)[0]
                       for row in curvatures)
for reversed_order in (False, True):
    equal(source_square(source, reversed_order), scale(identity, car_scalar),
          "complete magnetic scalar CAR square")
    equal(source_square(source_frame_tangent, reversed_order), scale(identity, frame_scalar),
          "complete noncommuting frame derivative scalar CAR square")
    require(frame_scalar <= 64 * car_scalar, "frame derivative relative source constant")
    for side in ("left", "right"):
        ordered = [skew_connection * entry if side == "left" else entry * skew_connection
                   for entry in source]
        positive_by_diagonal_dominance(
            scale(identity, 64 * car_scalar) - source_square(ordered, reversed_order),
            "complete ordered connection product " + side,
        )
    for sign in (-1, 1):
        joined = [skew_connection * entry + scale(entry * skew_connection, sign) for entry in source]
        positive_by_diagonal_dominance(
            scale(identity, 256 * car_scalar) - source_square(joined, reversed_order),
            "complete connection sum or difference",
        )
    positive_by_diagonal_dominance(
        scale(identity, 3136 * car_scalar) - source_square(density_daughter, reversed_order),
        "complete density daughter relative square",
    )

require((24 + 8 + 24) ** 2 == 3136, "two-incident complete constant")
require((12 + 4 + 12) ** 2 == 784, "one-bond complete constant")
require(sp.Rational(256, 16) == 16, "running connection constant")
require(sp.Rational(3136, 16) == 196, "running full-density constant")

proof_path = Path(__file__).with_name("complete_car_density_connection.md")
print(json.dumps({
    "status": "passed",
    "exact_assertions": assertions,
    "canonical_modes": number_of_modes,
    "all_fock_states": number_of_states,
    "original_magnetic_outputs": 4,
    "original_coherent_orders": 2,
    "complete_magnetic_car_scalar": str(car_scalar),
    "complete_frame_derivative_car_scalar": str(frame_scalar),
    "proof_sha256": hashlib.sha256(proof_path.read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "scope": "exact full-Fock algebra; no physical gauge integral or separated-current sign",
}, indent=2))
