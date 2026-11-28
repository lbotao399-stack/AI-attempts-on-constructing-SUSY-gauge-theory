#!/usr/bin/env python3
"""Exact complete auxiliary matrices for the full kinetic-placement identity.

This is a complete two-position, two-complex-mode auxiliary system, with
all four coherent source rows and both auxiliary fundamental indices.
It is not a representation restriction of the original gauge integral.
"""
from pathlib import Path
import hashlib
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
GROUPS = []
ASSERTIONS = 0


def require(condition, message):
    global ASSERTIONS
    if not condition:
        raise AssertionError(message)
    ASSERTIONS += 1


def zero(matrix):
    return all(sp.expand(entry) == 0 for entry in matrix)


def annihilator(mode):
    matrix = sp.zeros(4)
    for occupation in range(4):
        if occupation & (1 << mode):
            lower = occupation & ((1 << mode) - 1)
            matrix[occupation ^ (1 << mode), occupation] = (-1) ** lower.bit_count()
    return matrix


def record_group(name, start, **scope):
    GROUPS.append({"name": name, "assertions": ASSERTIONS - start, **scope})


start = ASSERTIONS
kinetic_half = sp.kronecker_product(sp.Matrix([[5, 3], [3, 5]]), sp.eye(4))
kinetic = kinetic_half ** 2
density_half = sp.diag(1, 17, 1, 17, 1, 1, 17, 17)
complete_density = density_half ** 2
polar = sp.zeros(8)
for occupation in range(4):
    first = density_half[occupation, occupation]
    second = density_half[4 + occupation, 4 + occupation]
    diagonal = 5 * (first + second)
    antisymmetric = 3 * (first - second)
    denominator = sp.sqrt(diagonal ** 2 + antisymmetric ** 2)
    require(denominator.is_Rational, "fixture polar factor is exact rational")
    polar[occupation, occupation] = diagonal / denominator
    polar[4 + occupation, 4 + occupation] = diagonal / denominator
    polar[occupation, 4 + occupation] = -antisymmetric / denominator
    polar[4 + occupation, occupation] = antisymmetric / denominator

potential_transfer = density_half * kinetic * density_half
kinetic_transfer = kinetic_half * complete_density * kinetic_half
potential_transfer_half = polar.T * kinetic_half * density_half
kinetic_transfer_half = kinetic_half * density_half * polar.T
require(zero(polar.T * polar - sp.eye(8)), "complete polar is unitary")
require(zero(potential_transfer_half - potential_transfer_half.T), "potential root Hermitian")
require(zero(kinetic_transfer_half - kinetic_transfer_half.T), "kinetic root Hermitian")
require(zero(potential_transfer_half ** 2 - potential_transfer), "potential root exact")
require(zero(kinetic_transfer_half ** 2 - kinetic_transfer), "kinetic root exact")
require(zero(polar * potential_transfer * polar.T - kinetic_transfer), "entire transfer conjugation")
require(zero(polar * density_half * kinetic - kinetic_transfer_half * kinetic_half), "left boundary half-power")
require(zero(kinetic * density_half * polar.T - kinetic_half * kinetic_transfer_half), "right boundary half-power")
for occupation in range(4):
    indices = [occupation, 4 + occupation]
    require(potential_transfer_half.extract(indices, indices).det() > 0,
            "each full positive block of potential root")
    require(kinetic_transfer_half.extract(indices, indices).det() > 0,
            "each full positive block of kinetic root")
record_group("complete_polar_and_boundary_factorization", start,
             gauge_positions=2, complex_modes=2, full_Fock_states=4,
             full_transfer_dimension=8)

start = ASSERTIONS
annihilators = [sp.kronecker_product(sp.eye(2), annihilator(mode)) for mode in range(2)]
for first in range(2):
    for second in range(2):
        target = sp.eye(8) if first == second else sp.zeros(8)
        require(zero(annihilators[first] * annihilators[second].T
                     + annihilators[second].T * annihilators[first] - target),
                "complete canonical anticommutator")
rows = [annihilators[0], annihilators[1], annihilators[0].T, annihilators[1].T]
sources = [rows[0] * complete_density, rows[1] * complete_density,
           complete_density * rows[2], complete_density * rows[3]]
pauli_x = sp.Matrix([[0, 1], [1, 0]])
pauli_y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
pauli_z = sp.diag(1, -1)
fundamental_first = sp.I * pauli_z
fundamental_second = (3 * sp.eye(2) + 4 * sp.I * pauli_x) / 5
outgoing = sp.diag(*([0] * 16))
incoming = sp.zeros(16)
for position in range(2):
    first = fundamental_first if position == 0 else fundamental_second
    second = fundamental_second.H if position == 0 else fundamental_first.H
    for occupation in range(4):
        indices = [2 * (4 * position + occupation), 2 * (4 * position + occupation) + 1]
        for row in range(2):
            for column in range(2):
                outgoing[indices[row], indices[column]] = first[row, column]
                incoming[indices[row], indices[column]] = second[row, column]
enlarged_kinetic_half = sp.kronecker_product(kinetic_half, sp.eye(2))
enlarged_kinetic_inverse_half = enlarged_kinetic_half.inv()
enlarged_density_half = sp.kronecker_product(density_half, sp.eye(2))
enlarged_polar = sp.kronecker_product(polar, sp.eye(2))
enlarged_transfer_half = sp.kronecker_product(kinetic_transfer_half, sp.eye(2))
for link in [outgoing, incoming]:
    require(zero(link.H * link - sp.eye(16)), "whole fundamental multiplication unitary")
    require(zero(link * enlarged_density_half - enlarged_density_half * link),
            "fundamental and Fock multiplication commute")
    require(zero(enlarged_polar * link * enlarged_polar.T * enlarged_transfer_half
                 - enlarged_transfer_half * enlarged_kinetic_inverse_half * link * enlarged_kinetic_half),
            "exact transformed link with full boundary")

kinetic_primitives = []
potential_marks = []
for index, source in enumerate(sources):
    primitive = kinetic_half * source * kinetic_half
    kinetic_primitives.append(primitive)
    expected = rows[index] * kinetic_transfer if index < 2 else kinetic_transfer * rows[index]
    require(zero(primitive - expected), "entire coherent primitive and its order")
    mark = density_half * kinetic * source * kinetic * density_half
    potential_marks.append(mark)
    require(zero(polar * mark * polar.T - kinetic_transfer_half * primitive * kinetic_transfer_half),
            "full source placement with both half-powers")
    enlarged_mark = sp.kronecker_product(mark, sp.eye(2))
    enlarged_primitive = sp.kronecker_product(primitive, sp.eye(2))
    for link in [outgoing, incoming]:
        transported = enlarged_kinetic_inverse_half * link * enlarged_kinetic_half
        paired_primitive = transported * enlarged_primitive * transported.H
        exact_conjugation = enlarged_polar * link * enlarged_mark * link.H * enlarged_polar.T
        require(zero(exact_conjugation - enlarged_transfer_half * paired_primitive * enlarged_transfer_half),
                "complete link-conjugated source including its adjoint order")
        for generator in [pauli_x, pauli_y, pauli_z]:
            full_generator = sp.kronecker_product(sp.eye(8), -sp.I * generator / 2)
            require(sp.expand(sp.trace(full_generator * (exact_conjugation
                    - enlarged_transfer_half * paired_primitive * enlarged_transfer_half))) == 0,
                    "all three full color traces")
    require(not zero(polar * mark * polar.T - primitive),
            "negative control: omitting both boundary factors fails")
record_group("all_coherent_rows_and_paired_link_placement", start,
             coherent_rows=4, fundamental_indices=2, color_generators=3,
             full_enlarged_dimension=16)

start = ASSERTIONS
for left, right in [(0, 0), (1, 2), (10, 22)]:
    for first, second in [(0, 2), (1, 3)]:
        original = sp.trace(potential_transfer ** left * potential_marks[first]
                            * potential_transfer ** right * potential_marks[second])
        placed = sp.trace(kinetic_transfer ** (left + 1) * kinetic_primitives[first]
                          * kinetic_transfer ** (right + 1) * kinetic_primitives[second])
        require(original == placed, "exact complete two-strip thermal padding")
for scalar in [sp.Rational(2, 3), sp.Rational(7, 5)]:
    for index in range(4):
        mark = scalar ** 2 * potential_marks[index]
        exact_placed = scalar ** 2 * kinetic_transfer_half * kinetic_primitives[index] * kinetic_transfer_half
        require(zero(polar * mark * polar.T - exact_placed), "exact hopping scalar squared")
        omitted_primitive_scalar = scalar * kinetic_transfer_half * kinetic_primitives[index] * kinetic_transfer_half
        require(not zero(polar * mark * polar.T - omitted_primitive_scalar),
                "negative control: primitive hopping factor cannot be omitted")
require(not zero(enlarged_polar * outgoing * enlarged_polar.T - outgoing),
        "negative control: polar-conjugated link is not the bare link")
record_group("thermal_padding_and_normalization_negative_controls", start,
             thermal_exponent_pairs=[[0, 0], [1, 2], [10, 22]],
             original_period_36_pair_included=True)

assert ASSERTIONS == sum(group["assertions"] for group in GROUPS)
receipt = {
    "input_commit": "5adae318448dc7b80b2eb4d7273e38c138725f3f",
    "author": "ChatGPT, GPT-6 Astra Pro, /root",
    "groups_passed": len(GROUPS),
    "assertions_passed": ASSERTIONS,
    "groups": GROUPS,
    "proof_sha256": hashlib.sha256((HERE / "exact_kinetic_placement.md").read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "arithmetic": "Exact rational and Gaussian-rational matrices only; all rational polar factors verified.",
    "scope": "Complete stated auxiliary system. Not a physical gauge integral, physical truncation, uniform-bound proof or acceptance credit.",
}
(HERE / "exact_kinetic_placement_checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({key: receipt[key] for key in ["groups_passed", "assertions_passed", "proof_sha256"]}))
