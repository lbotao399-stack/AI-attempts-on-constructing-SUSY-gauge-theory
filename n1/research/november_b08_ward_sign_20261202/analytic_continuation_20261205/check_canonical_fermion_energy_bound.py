#!/usr/bin/env python3
"""Exact full six-mode Gaussian and kinetic-order replay."""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


assertions = 0


def require(condition, label):
    global assertions
    if not condition:
        raise AssertionError(label)
    assertions += 1


def full_matrix(value):
    return DomainMatrix.from_Matrix(value.applyfunc(sp.expand)).convert_to(QQ_I)


def adjoint(value):
    return value.applyfunc(
        lambda entry: QQ_I.dtype(entry.x, -entry.y), QQ_I
    ).transpose()


def scale(value, coefficient):
    return value.mul(QQ_I.convert(coefficient))


def equal(left, right, label):
    require((left - right).is_zero_matrix, label)


def positive_ldl(value, label):
    """Exact Hermitian elimination on every row; no state is discarded."""
    equal(value, adjoint(value), label + ": Hermitian")
    entries = value.to_list()
    for pivot in range(value.shape[0]):
        diagonal = entries[pivot][pivot]
        require(diagonal.y == 0 and diagonal.x > 0, label + ": positive pivot")
        for row in range(pivot + 1, value.shape[0]):
            factor = entries[row][pivot] / diagonal
            if not factor:
                continue
            for column in range(row, value.shape[0]):
                entries[row][column] -= factor * entries[pivot][column]
                entries[column][row] = QQ_I.dtype(
                    entries[row][column].x, -entries[row][column].y
                )
        for row in range(pivot + 1, value.shape[0]):
            entries[row][pivot] = entries[pivot][row] = QQ_I.zero


number_of_modes = 6
number_of_states = 1 << number_of_modes
identity = full_matrix(sp.eye(number_of_states))
zero = full_matrix(sp.zeros(number_of_states))


def annihilator(mode):
    value = sp.zeros(number_of_states)
    for occupied in range(number_of_states):
        if occupied & (1 << mode):
            value[occupied ^ (1 << mode), occupied] = (
                -1 if (occupied & ((1 << mode) - 1)).bit_count() % 2 else 1
            )
    return full_matrix(value)


annihilators = [annihilator(mode) for mode in range(number_of_modes)]
creators = [adjoint(value) for value in annihilators]
for first, second in itertools.product(range(number_of_modes), repeat=2):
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


def pair(coefficient):
    require(coefficient.T == -coefficient, "full antisymmetric pairing")
    value = zero
    for first in range(number_of_modes):
        for second in range(first + 1, number_of_modes):
            value += scale(
                annihilators[first] * annihilators[second],
                coefficient[first, second],
            )
    return value


def exponential_of_pair(value):
    result = identity
    power = identity
    for degree in range(1, number_of_modes // 2 + 1):
        power = power * value
        result += scale(power, sp.Rational(1, sp.factorial(degree)))
    require((power * value).is_zero_matrix, "complete pairing exponential")
    return result


occupations = [
    [mode for mode in range(number_of_modes) if state & (1 << mode)]
    for state in range(number_of_states)
]


def exterior_operator(coefficient):
    value = sp.zeros(number_of_states)
    for row, column in itertools.product(range(number_of_states), repeat=2):
        if len(occupations[row]) == len(occupations[column]):
            value[row, column] = coefficient.extract(
                occupations[row], occupations[column]
            ).det()
    return full_matrix(value)


reflection_vector = sp.Matrix([1, 2, 2])
orthogonal = sp.eye(3) - sp.Rational(2, 9) * (
    reflection_vector * reflection_vector.T
)
require(orthogonal.T * orthogonal == sp.eye(3), "complete colour frame")
eigenvalues = [sp.Rational(1, 2), sp.Rational(2), sp.Rational(13, 2)]
number = sp.kronecker_product(
    sp.eye(2), orthogonal * sp.diag(*eigenvalues) * orthogonal.T
)
require(number.T == number, "real symmetric full number matrix")
require(min(eigenvalues) == sp.Rational(1, 2), "lower endpoint retained")
require(max(eigenvalues) == sp.Rational(13, 2), "upper endpoint retained")
pairing_colour = sp.Matrix([
    [sp.Rational(1, 4), (1 + sp.I) / 10, sp.Rational(1, 12)],
    [(1 + sp.I) / 10, sp.I / 5, -sp.I / 8],
    [sp.Rational(1, 12), -sp.I / 8, (1 + sp.I) / 6],
])
pairing = 3 * sp.kronecker_product(
    sp.Matrix([[0, 1], [-1, 0]]), pairing_colour
)
require(number * pairing != pairing * number, "noncommuting number/pairing")
positive_ldl(
    full_matrix(9 * sp.eye(number_of_modes) - pairing.H * pairing),
    "complete pairing norm bound",
)

pair_operator = pair(pairing)
left = exponential_of_pair(scale(pair_operator, -1))
left_inverse = exponential_of_pair(pair_operator)
equal(left * left_inverse, identity, "full left-factor inverse")
middle = scale(exterior_operator(number.inv()), number.det())
middle_inverse = scale(exterior_operator(number), 1 / number.det())
equal(middle * middle_inverse, identity, "complete number-factor inverse")
density = left * middle * adjoint(left)
density_inverse = adjoint(left_inverse) * middle_inverse * left_inverse
equal(density, adjoint(density), "complete Gaussian Hermiticity")
equal(density * density_inverse, identity, "right complete Gaussian inverse")
equal(density_inverse * density, identity, "left complete Gaussian inverse")
positive_ldl(density, "complete Gaussian positivity")

lower = sp.BlockMatrix([
    [sp.eye(6), sp.zeros(6)],
    [-pairing, sp.eye(6)],
]).as_explicit()
diagonal = sp.diag(number.inv(), number.T)
upper = sp.BlockMatrix([
    [sp.eye(6), -pairing.H],
    [sp.zeros(6), sp.eye(6)],
]).as_explicit()
conjugation = (lower * diagonal * upper).applyfunc(sp.expand)
require(conjugation == conjugation.H, "full inverse conjugation Hermiticity")
require(
    conjugation.inv()
    == sp.BlockMatrix([
        [number + pairing.H * number.T.inv() * pairing,
         pairing.H * number.T.inv()],
        [number.T.inv() * pairing, number.T.inv()],
    ]).as_explicit().applyfunc(sp.expand),
    "complete forward/inverse Nambu order",
)
positive_ldl(
    full_matrix(104**2 * sp.eye(12) - conjugation.H * conjugation),
    "complete conjugation norm bound",
)
for row in range(2 * number_of_modes):
    expected = zero
    for column, value in enumerate(annihilators + creators):
        expected += scale(value, conjugation[row, column])
    equal(
        density_inverse * (annihilators + creators)[row] * density,
        expected,
        "entire original annihilation/creation row",
    )

smears = [
    sp.Matrix([1, 0, 0, 0, 0, 0]),
    sp.Matrix([0, 0, 0, 0, 0, sp.I]),
    sp.Matrix([89, -4 * sp.I, -6, -8 * sp.I, -10, -12 * sp.I]) / 91,
]
unitaries = []
relative_upper_forms = []
for smear in smears:
    require((smear.H * smear)[0] == 1, "normalized complete Majorana smear")
    unitary = zero
    for mode in range(number_of_modes):
        unitary += scale(annihilators[mode], sp.conjugate(smear[mode]))
        unitary += scale(creators[mode], smear[mode])
    equal(unitary, adjoint(unitary), "complete Majorana selfadjointness")
    equal(unitary * unitary, identity, "complete Majorana unitarity")
    conjugated = density_inverse * unitary * density
    coefficient = smear.H.row_join(smear.T) * conjugation
    squared_coefficient = sp.simplify((coefficient * coefficient.H)[0])
    require(squared_coefficient <= 2 * 104**2, "full coefficient norm price")
    equal(
        conjugated * adjoint(conjugated)
        + adjoint(conjugated) * conjugated,
        scale(identity, squared_coefficient),
        "complete two-order conjugated canonical square",
    )
    require(2 * 104**2 == 21632 < 21904 == 148**2, "strict rational constant")
    relative_upper = scale(density, 148) - unitary * density * unitary
    relative_lower = scale(unitary * density * unitary, 148) - density
    positive_ldl(relative_upper, "entire relative-density upper form")
    equal(
        relative_lower, unitary * relative_upper * unitary,
        "entire relative-density lower congruence",
    )
    relative_upper_forms.append(relative_upper)
    unitaries.append(unitary)

# Two gauge values, every Fock occupation, and a genuinely noncommuting
# kinetic sandwich. This finite algebra fixture is not a gauge law.
other_number = sp.diag(
    sp.Rational(3, 2), sp.Rational(5, 2), sp.Rational(7, 2),
    sp.Rational(9, 2), sp.Rational(11, 2), sp.Rational(13, 2),
)
other_density = scale(
    exterior_operator(other_number.inv()), other_number.det()
)
gauge_half = sp.Matrix([[2, 1], [1, 2]])
gauge_weight = sp.diag(1, 3)
kinetic_half = full_matrix(sp.kronecker_product(gauge_half, sp.eye(64)))
kinetic = kinetic_half * kinetic_half
complete_density = full_matrix(
    sp.diag(density.to_Matrix(), other_density.to_Matrix())
)
complete_weight = full_matrix(
    sp.kronecker_product(gauge_weight, sp.eye(64))
)
require(
    not (kinetic * complete_density - complete_density * kinetic).is_zero_matrix,
    "kinetic and Gaussian factors genuinely noncommute",
)
transfer = kinetic_half * complete_weight * complete_density * kinetic_half
equal(transfer, adjoint(transfer), "complete kinetic transfer Hermiticity")
for unitary, upper_form in zip(unitaries, relative_upper_forms):
    complete_unitary = full_matrix(
        sp.kronecker_product(sp.eye(2), unitary.to_Matrix())
    )
    equal(
        complete_unitary * kinetic_half, kinetic_half * complete_unitary,
        "constant Majorana commutes with the entire kinetic half",
    )
    equal(
        complete_unitary * complete_weight, complete_weight * complete_unitary,
        "constant Majorana commutes with the scalar gauge weight",
    )
    other_upper = scale(other_density, 148) - unitary * other_density * unitary
    positive_ldl(other_upper, "second entire relative-density form")
    complete_upper = full_matrix(
        sp.diag(upper_form.to_Matrix(), other_upper.to_Matrix())
    )
    equal(
        scale(transfer, 148) - complete_unitary * transfer * complete_unitary,
        kinetic_half * complete_weight * complete_upper * kinetic_half,
        "exact complete kinetic order and positive congruence",
    )
    equal(
        scale(complete_unitary * transfer * complete_unitary, 148) - transfer,
        complete_unitary
        * (scale(transfer, 148) - complete_unitary * transfer * complete_unitary)
        * complete_unitary,
        "exact complete transfer lower congruence",
    )

root = Path(__file__).resolve().parent
print(json.dumps({
    "status": "PASS",
    "assertions": assertions,
    "fermion_modes": number_of_modes,
    "fock_states": number_of_states,
    "complete_nambu_rows": 2 * number_of_modes,
    "normalized_majorana_smears": len(smears),
    "kinetic_fixture_dimension": 2 * number_of_states,
    "analytic_log_domain_not_inferred_from_fixture": True,
    "sha256": {
        name: hashlib.sha256((root / name).read_bytes()).hexdigest()
        for name in [
            "canonical_fermion_energy_bound.md",
            "check_canonical_fermion_energy_bound.py",
        ]
    },
}, indent=2))
