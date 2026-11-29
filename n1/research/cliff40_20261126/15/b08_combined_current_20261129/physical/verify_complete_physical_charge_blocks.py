#!/usr/bin/env python3
"""Exact SU(2) audits for the physical charge-block reduction.

These are representation calculations, not a finite truncation or numerical
integration of the Wilson lattice. The full operator proof is in the companion
manuscript. No physical current-relative estimate is asserted by this script.
"""

import json
import platform
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
I = sp.I
QUATERNION = sp.symbols("q0:4", real=True)
OTHER_QUATERNION = sp.symbols("r0:4", real=True)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -I], [I, 0]]),
    sp.Matrix([[1, 0], [0, -1]]),
)


def fundamental(coordinates):
    value = coordinates[0] * sp.eye(2)
    for coordinate, pauli in zip(coordinates[1:], PAULI):
        value += I * coordinate * pauli
    return value


FUNDAMENTAL = fundamental(QUATERNION)
ADJOINT = sp.Matrix(
    3, 3,
    lambda row, column: sp.expand(
        sp.trace(PAULI[row] * FUNDAMENTAL * PAULI[column]
                 * FUNDAMENTAL.adjoint()) / 2
    ),
)
CHARACTER = (
    sp.Integer(1),
    2 * QUATERNION[0],
    4 * QUATERNION[0] ** 2 - 1,
    8 * QUATERNION[0] ** 3 - 4 * QUATERNION[0],
)


def haar_scalar(expression, coordinates=QUATERNION):
    """Normalized Haar on SU(2)=S^3, exactly on polynomial entries.

    E[prod q_i^(2a_i)] = prod (1/2)_(a_i)/(2)_(sum a_i);
    every monomial with an odd exponent has integral zero.
    """
    total = sp.Integer(0)
    for powers, coefficient in sp.Poly(sp.expand(expression),
                                      *coordinates).terms():
        if any(power % 2 for power in powers):
            continue
        halves = tuple(power // 2 for power in powers)
        moment = sp.prod(sp.rf(sp.Rational(1, 2), power)
                         for power in halves) / sp.rf(2, sum(halves))
        total += coefficient * moment
    return sp.expand(total)


def haar_matrix(matrix, coordinates=QUATERNION):
    return matrix.applyfunc(lambda value: haar_scalar(value, coordinates))


def exact_zero(value):
    if isinstance(value, sp.MatrixBase):
        assert all(sp.expand(entry) == 0 for entry in value), value
    else:
        assert sp.expand(value) == 0, value


def unit_quaternion_zero(matrix):
    relation = sum(coordinate ** 2 for coordinate in QUATERNION) - 1
    for entry in matrix:
        exact_zero(sp.rem(sp.expand(entry), relation, QUATERNION[0]))


def check_one_endpoint_filters():
    exact_zero(haar_scalar(1) - 1)
    exact_zero(haar_scalar(QUATERNION[0] ** 2) - sp.Rational(1, 4))
    exact_zero(haar_scalar(QUATERNION[0] ** 4) - sp.Rational(1, 8))
    exact_zero(haar_scalar(QUATERNION[0] ** 2 * QUATERNION[1] ** 2)
               - sp.Rational(1, 24))
    exact_zero(2 * haar_matrix(CHARACTER[1] * FUNDAMENTAL) - sp.eye(2))
    exact_zero(3 * haar_matrix(CHARACTER[2] * ADJOINT) - sp.eye(3))
    exact_zero(haar_matrix(FUNDAMENTAL))
    exact_zero(haar_matrix(ADJOINT))
    exact_zero(3 * haar_matrix(CHARACTER[2] * FUNDAMENTAL))
    exact_zero(2 * haar_matrix(CHARACTER[1] * ADJOINT))
    for first in range(4):
        for second in range(4):
            exact_zero(haar_scalar(CHARACTER[first] * CHARACTER[second])
                       - (1 if first == second else 0))
    return {
        "name": "one_endpoint_exact_character_filters",
        "passed": True,
        "details": {
            "character_convention": "highest weight n, dimension n+1, spin n/2",
            "fundamental_filter_factor": 2,
            "adjoint_filter_factor": 3,
            "character_orthogonality_pairs": 16,
            "unweighted_colored_average_is_zero": True,
            "arithmetic": "exact rational with the imaginary unit",
        },
    }


def check_both_endpoint_orientations():
    other = fundamental(OTHER_QUATERNION)
    other_character = 2 * OTHER_QUATERNION[0]
    # Vectorization of h_x U h_y^(-1) uses the contragredient
    # representation at the right endpoint: complex conjugation of the
    # unitary fundamental matrix, not its adjoint as a represented matrix.
    for first, second in ((FUNDAMENTAL, other.conjugate()),
                          (FUNDAMENTAL.conjugate(), other)):
        complete = sp.kronecker_product(first, second)
        filtered = 4 * haar_matrix(
            haar_matrix(CHARACTER[1] * other_character * complete),
            OTHER_QUATERNION,
        )
        exact_zero(filtered - sp.eye(4))
        exact_zero(haar_matrix(haar_matrix(complete), OTHER_QUATERNION))
        incorrect_physical_middle = haar_matrix(
            haar_matrix(CHARACTER[1] * complete), OTHER_QUATERNION
        )
        exact_zero(incorrect_physical_middle)
    return {
        "name": "both_oriented_fundamental_endpoint_pairs",
        "passed": True,
        "details": {
            "outgoing_and_incoming_orders_checked": 2,
            "right_endpoint_representation": "contragredient fundamental",
            "endpoint_filter_factor": 4,
            "retained_endpoint_representation_dimension": 4,
            "physical_middle_replacement_deletes_the_charged_channel": True,
            "all_other_sites_use_the_trivial_character": True,
        },
    }


def creator_projections():
    tensor = sp.kronecker_product(FUNDAMENTAL, ADJOINT)
    fundamental_projection = 2 * haar_matrix(CHARACTER[1] * tensor)
    spin_three_halves_projection = 4 * haar_matrix(CHARACTER[3] * tensor)
    return tensor, fundamental_projection, spin_three_halves_projection


def check_creator_decomposition():
    _, fundamental_projection, spin_three_halves_projection = creator_projections()
    exact_zero(CHARACTER[1] * CHARACTER[2] - CHARACTER[1] - CHARACTER[3])
    exact_zero(fundamental_projection + spin_three_halves_projection - sp.eye(6))
    for projection, rank in ((fundamental_projection, 2),
                             (spin_three_halves_projection, 4)):
        exact_zero(projection ** 2 - projection)
        exact_zero(projection.adjoint() - projection)
        exact_zero(sp.trace(projection) - rank)
        assert projection.rank() == rank
    exact_zero(fundamental_projection * spin_three_halves_projection)
    exact_zero(spin_three_halves_projection * fundamental_projection)
    source_first_component = sp.eye(6)[:, 0]
    surviving_vector = spin_three_halves_projection * source_first_component
    assert surviving_vector != sp.zeros(6, 1)
    exact_zero((surviving_vector.adjoint() * surviving_vector)[0]
               - sp.Rational(2, 3))
    return {
        "name": "creator_adjoint_times_fundamental_retains_spin_three_halves",
        "passed": True,
        "details": {
            "fundamental_tensor_adjoint_dimension": 6,
            "fundamental_component_rank": 2,
            "spin_three_halves_component_rank": 4,
            "prematurely_discarded_fixture_vector_squared_norm": "2/3",
            "two_endpoint_spin_three_halves_filter_factor": 8,
            "premature_unrestricted_vector_deletion_is_rejected": True,
        },
    }


def check_exact_return_intertwiner():
    tensor, fundamental_projection, spin_three_halves_projection = creator_projections()
    # The standard equivariant map has blocks sigma_j.  The tensor basis is
    # fundamental first, adjoint second. No physical Wilson mode is truncated.
    intertwiner = sp.Matrix(
        6, 2,
        lambda row, column: PAULI[row % 3][row // 3, column],
    )
    unit_quaternion_zero(tensor * intertwiner - intertwiner * FUNDAMENTAL)
    exact_zero(intertwiner.adjoint() * intertwiner - 3 * sp.eye(2))
    exact_zero(intertwiner * intertwiner.adjoint() / 3
               - fundamental_projection)
    exact_zero(intertwiner.adjoint() * spin_three_halves_projection)
    exact_zero(spin_three_halves_projection * intertwiner)
    exact_zero(intertwiner.adjoint() * fundamental_projection
               - intertwiner.adjoint())
    for pauli in PAULI:
        generator = -I * pauli / 2
        exact_zero(generator.adjoint() + generator)
    return {
        "name": "exact_fundamental_return_after_complete_output_contraction",
        "passed": True,
        "details": {
            "intertwining_identity": "exact modulo the unit-quaternion relation",
            "return_map_gram": "3 times the 2 by 2 identity",
            "spin_three_halves_killed_only_by_the_return": True,
            "reverse_intertwiner_is_the_exact_adjoint": True,
            "original_color_generators_are_antihermitian": True,
            "physical_operator_identity_requires_the_manuscript_adjoint_proof": True,
        },
    }


def main():
    groups = []
    for check in (check_one_endpoint_filters, check_both_endpoint_orientations,
                  check_creator_decomposition, check_exact_return_intertwiner):
        print("Running " + check.__name__, flush=True)
        groups.append(check())
        print("Passed " + groups[-1]["name"], flush=True)
    receipt = {
        "input_pr": 216,
        "input_commit": "81a376f2a912e78a72fd602c28aadc750c7754f8",
        "input_tree": "93b621f0eaaa8e0d330b322ed5701828dfa9018e",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/combined_physical",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "exact_check_groups": len(groups),
        "groups": groups,
        "checks_are_finite_representation_audits": True,
        "original_Wilson_Hilbert_space_truncated": False,
        "full_interacting_N36_integral_executed": False,
        "physical_signed_smallness_bound_proved": False,
        "new_scored_leaf": None,
    }
    (HERE / "complete_physical_charge_blocks_checks.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    )
    print(json.dumps({"exact_check_groups": len(groups), "passed": True,
                      "physical_signed_smallness_bound_proved": False},
                     sort_keys=True))


if __name__ == "__main__":
    main()
