#!/usr/bin/env python3
"""Exact complete CAR and kinetic-placement algebra; no Wilson integral."""
from pathlib import Path
import hashlib
import json

import sympy as sp


HERE = Path(__file__).resolve().parent
assertions = 0
groups = []


def require(value, label):
    global assertions
    if not value:
        raise AssertionError(label)
    assertions += 1


def zero(rows, columns=None):
    return sp.SparseMatrix(rows, rows if columns is None else columns, {})


def annihilation(mode, count):
    dimension = 1 << count
    return sp.SparseMatrix(dimension, dimension, {
        (bits ^ (1 << mode), bits): (-1) ** (
            (bits & ((1 << mode) - 1)).bit_count()
        )
        for bits in range(dimension) if bits & (1 << mode)
    })


def is_zero(matrix):
    return all(sp.expand(x) == 0 for x in matrix.todok().values())


def product(*matrices):
    """Multiply in the exact Gaussian-rational field, without expression swell."""
    value = matrices[0].to_DM().convert_to(sp.QQ_I).to_sparse()
    for matrix in matrices[1:]:
        value = value.matmul(matrix.to_DM().convert_to(sp.QQ_I).to_sparse())
    return sp.SparseMatrix(value.to_Matrix())


def row_expression(operator, row):
    adjoint = row.conjugate().T
    difference = product(adjoint, row) - product(row, adjoint)
    return (product(adjoint, operator, row) - product(row, operator, adjoint)
            - (product(difference, operator) + product(operator, difference)) / 2)


def complete_expression(operator, rows):
    return sum((row_expression(operator, row) for row in rows),
               zero(operator.rows))


mass = sp.Rational(1, 2592)
base = 1 + mass
modes = 6
dimension = 1 << modes
identity = sp.eye(dimension)
c = [annihilation(j, modes) for j in range(modes)]
cd = [row.T for row in c]
linear = c + cd
for j in range(modes):
    for k in range(modes):
        require(c[j] * cd[k] + cd[k] * c[j]
                == (identity if j == k else zero(dimension)),
                f"complete annihilator/creator CAR {j},{k}")
        require(c[j] * c[k] + c[k] * c[j] == zero(dimension),
                f"complete annihilator CAR {j},{k}")


def density_fixture(reverse=False):
    offsets = list(range(modes))
    if reverse:
        offsets.reverse()
    b = [base + sp.Rational(j, 6) for j in offsets]
    B = sp.diag(*b)
    Bi = sp.diag(*[1 / x for x in b])
    pairing = zero(modes)
    for j in range(modes):
        k = (j + 1) % modes
        value = sp.Rational(j + 1, 30 if not reverse else 40)
        pairing[j, k] = value
        pairing[k, j] = -value
    generator = sum((-pairing[j, k] * c[j] * c[k] / 2
                     for j in range(modes) for k in range(modes)),
                    zero(dimension))
    require(generator ** 4 == zero(dimension), "full pairing nilpotence")
    exponential = identity + generator + generator ** 2 / 2 + generator ** 3 / 6
    inverse_exponential = identity - generator + generator ** 2 / 2 - generator ** 3 / 6
    require(exponential * inverse_exponential == identity,
            "complete pairing exponential and inverse")
    entries = [sp.prod(b[j] for j in range(modes)
                       if not bits & (1 << j)) for bits in range(dimension)]
    require(all(value > 0 for value in entries),
            "every occupation in positive number density")
    density = sp.SparseMatrix(exponential * sp.diag(*entries) * exponential.T)
    inverse = sp.SparseMatrix(inverse_exponential.T
                             * sp.diag(*[sp.Integer(1) / x for x in entries])
                             * inverse_exponential)
    require(density * inverse == identity, "complete density inverse")
    require(density == density.T, "complete density adjoint")
    canonical = sp.SparseMatrix(sp.BlockMatrix([
        [B + pairing.T * Bi * pairing, pairing.T * Bi],
        [Bi * pairing, Bi],
    ]).as_explicit())
    canonical_inverse = sp.SparseMatrix(sp.BlockMatrix([
        [Bi, -Bi * pairing.T],
        [-pairing * Bi, B.T + pairing * Bi * pairing.T],
    ]).as_explicit())
    require(canonical * canonical_inverse == sp.eye(2 * modes),
            "complete canonical inverse")
    for j, row in enumerate(linear):
        image = sum((canonical[j, k] * linear[k]
                     for k in range(2 * modes)), zero(dimension))
        require(is_zero(density * row - image * density),
                f"full canonical conjugation row {j}")
    require(pairing * B != B * pairing,
            "noncommuting complete pairing and number coefficients")
    coefficient = sp.diag(*([1] * modes + [-1] * modes))
    coefficient -= (canonical_inverse * coefficient
                    + coefficient * canonical_inverse) / 2
    predicted = sp.diag(sp.eye(modes) - Bi,
                        B.T - sp.eye(modes) + pairing * Bi * pairing.T)
    require(coefficient == predicted,
            "exact complete grading coefficient")
    full_left = complete_expression(density, c)
    full_right = sum((coefficient[j, k] * linear[j].T * density * linear[k]
                      for (j, k) in coefficient.todok()), zero(dimension))
    require(is_zero(full_left - full_right),
            "complete summed CAR density identity")
    require(all(1 / base - 1 / x >= 0 for x in b),
            "upper complete coefficient positive mass remainder")
    require(B.T - base * sp.eye(modes)
            == sp.diag(*[x - base for x in b]),
            "lower complete coefficient positive mass remainder")
    return density, inverse, B, Bi, pairing, canonical_inverse, full_left


fixtures = [density_fixture(False), density_fixture(True)]
coefficients = [
    sp.Matrix([[sp.Rational(j + 1, 7) + sp.I * sp.Rational((j % 2) + 1, 11)
                for j in range(modes)]]),
    sp.Matrix([[sp.Rational(j + 2, 9) - sp.I * sp.Rational(j + 1, 13)
                for j in range(modes)]]),
]
annihilator_rows = []
for fixture_number, (fixture, coefficient) in enumerate(zip(fixtures, coefficients)):
    density, inverse, B, Bi, pairing, canonical_inverse, full_left = fixture
    row = sum((coefficient[j] * c[j] for j in range(modes)), zero(dimension))
    annihilator_rows.append(row)
    require(all(coefficient[j] != 0 for j in range(modes)),
            "all canonical modes present in weighted annihilator")
    commutator = product(density, row) - product(row, density)
    contact = (coefficient * (sp.eye(modes) - Bi)
               * coefficient.conjugate().T)[0]
    predicted = product(commutator.conjugate().T, inverse, commutator) + contact * density
    require(is_zero(row_expression(density, row) - predicted),
            "exact weighted annihilation-row contact identity")
    require(sp.simplify(contact - mass / base
                        * (coefficient * coefficient.conjugate().T)[0]) >= 0,
            "positive bare-mass weighted contact")
    creator = row.conjugate().T
    creator_coefficient = sp.zeros(1, 2 * modes)
    creator_coefficient[:, modes:] = coefficient.conjugate()
    creator_contact = (creator_coefficient
                       * (sp.eye(2 * modes) - canonical_inverse)
                       * creator_coefficient.conjugate().T)[0]
    creator_commutator = product(density, creator) - product(creator, density)
    require(is_zero(row_expression(density, creator)
                    - product(creator_commutator.conjugate().T, inverse, creator_commutator)
                    - creator_contact * density),
            "complete creator contact identity")
    require(sp.simplify(creator_contact) < 0,
            "creator contact retains its opposite sign")
    require(is_zero(row_expression(density, creator)
                    + row_expression(density, row)),
            "both coherent order expressions retain opposite signs")
groups.append("complete six-mode CAR, noncommuting Gaussian density, all source orders")

# Two complete auxiliary gauge states, all 64 occupations at each state.
# This verifies operator composition; neither state is a physical SU(2) field.
kinetic_half_two = sp.Matrix([[2, 1], [1, 2]]) / 3
kinetic_half = sp.SparseMatrix(sp.kronecker_product(kinetic_half_two, identity))
density_multiplication = sp.SparseMatrix(sp.diag(fixtures[0][0],
                                               sp.Rational(3, 5) * fixtures[1][0]))
transfer = product(kinetic_half, density_multiplication, kinetic_half)
global_c = [sp.SparseMatrix(sp.kronecker_product(sp.eye(2), row)) for row in c]
for row in global_c:
    require(is_zero(kinetic_half * row - row * kinetic_half),
            "complete canonical row commutes with kinetic kernel")
require(is_zero(complete_expression(transfer, global_c)
                - product(kinetic_half, sp.diag(fixtures[0][6],
                           sp.Rational(3, 5) * fixtures[1][6]), kinetic_half)),
        "exact unweighted linear cone through complete kinetic congruence")
row = sp.SparseMatrix(sp.diag(*annihilator_rows))
adjoint = row.conjugate().T
difference = product(adjoint, row) - product(row, adjoint)
comm = lambda left, right: product(left, right) - product(right, left)
correction = (
    product(comm(adjoint, kinetic_half), density_multiplication, kinetic_half, row)
    + product(kinetic_half, adjoint, density_multiplication, comm(kinetic_half, row))
    - product(comm(row, kinetic_half), density_multiplication, kinetic_half, adjoint)
    - product(kinetic_half, row, density_multiplication, comm(kinetic_half, adjoint))
    - product(comm(difference, kinetic_half), density_multiplication, kinetic_half) / 2
    - product(kinetic_half, density_multiplication, comm(kinetic_half, difference)) / 2
)
require(is_zero(row_expression(transfer, row)
                - product(kinetic_half, row_expression(density_multiplication, row),
                          kinetic_half) - correction),
        "all six exact weighted kinetic correction terms")
require(not is_zero(correction), "weighted kinetic correction is retained")
require(is_zero(correction - correction.conjugate().T),
        "whole weighted correction is Hermitian")
require(not is_zero(comm(kinetic_half, difference)),
        "quadratic CAR-row commutator is retained")
groups.append("full two-state gauge and 64-state Fock kinetic composition and six corrections")

# A complete auxiliary counterexample to the unrestricted weighted extension.
number_density = sp.diag(*[base ** (modes - bits.bit_count())
                          for bits in range(dimension)])
counterexample_transfer = sp.SparseMatrix(sp.kronecker_product(
    kinetic_half_two ** 2, number_density))
full_annihilator = sum(c, zero(dimension)) / 6
counterexample_row = sp.SparseMatrix(sp.kronecker_product(
    sp.diag(1, -1), full_annihilator))
vacuum = sp.zeros(dimension, 1)
vacuum[0] = 1
witness = sp.kronecker_product(sp.Matrix([1, -1]), vacuum)
negative = (witness.conjugate().T
            * row_expression(counterexample_transfer, counterexample_row)
            * witness)[0]
require(sp.simplify(negative - base ** 5 * (mass - 8) / 27) == 0,
        "exact complete auxiliary negative quadratic form")
require(negative < 0, "weighted transfer inequality fails without corrections")
require(counterexample_transfer.rows == 128,
        "all auxiliary gauge states and Fock occupations retained")
require(all(any(entry != 0 for entry in original.todok().values())
            for original in c), "all six modes remain")
require(not (transfer.atoms(sp.Float) | correction.atoms(sp.Float)
             | counterexample_transfer.atoms(sp.Float)),
        "all coefficients and outputs exact")
groups.append("complete auxiliary weighted failure and exact mass coefficient")

receipt = {
    "author": "ChatGPT, GPT-6 Astra Pro, /root/temporal_mass",
    "human_operator": "Li Botao",
    "input_commit": "5adae318448dc7b80b2eb4d7273e38c138725f3f",
    "status": "passed",
    "primary_group_count": len(groups),
    "primary_groups": groups,
    "exact_assertions": assertions,
    "complete_canonical_modes": modes,
    "complete_fock_dimension": dimension,
    "complete_auxiliary_gauge_fock_dimension": 128,
    "all_modes_states_and_source_orders_retained": True,
    "counterexample_quadratic_form": str(negative),
    "counterexample_scope": "failure of universal weighted kinetic extension; not original Wilson data",
    "interacting_N36_integral_executed": False,
    "physical_numerator_sign_or_mass_gap_claimed": False,
    "new_completion_credit": "0",
    "proof_sha256": hashlib.sha256(
        (HERE / "full_transfer_canonical_row_inequality.md").read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
(HERE / "full_transfer_canonical_row_inequality_checks.json").write_text(
    json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"status": "passed", "primary_group_count": len(groups),
                  "exact_assertions": assertions,
                  "counterexample_quadratic_form": str(negative)}))
