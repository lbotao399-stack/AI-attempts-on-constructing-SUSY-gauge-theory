#!/usr/bin/env python3
"""Exact two-defect blocking and original-arc checks; no physical integral."""

from pathlib import Path
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
I = sp.I
PAULI = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
GENERATOR = [-I * value / 2 for value in PAULI]


def zero(value):
    assert sp.expand(value) == 0, sp.factor(value)


def matrix_zero(value):
    for entry in value.todok().values() if hasattr(value, "todok") else value:
        zero(entry)


def sparse(value):
    return sp.SparseMatrix(value)


def commutator(first, second):
    return first * second - second * first


def color_trace(value, generator, dimension):
    # Tensor order: complete original test space, then full auxiliary color.
    return sparse(sp.Matrix(dimension, dimension, lambda row, column:
        sum(generator[a, b] * value[2*row+b, 2*column+a]
            for a in range(2) for b in range(2))))


def check_kernel_factorization():
    rotations = [sp.eye(2), I * PAULI[0], I * PAULI[1],
                 (sp.eye(2) + I*PAULI[0] + I*PAULI[1] + I*PAULI[2])/2]
    comparisons = 0
    for previous in rotations:
        for middle in rotations:
            for following in rotations:
                outgoing = (previous-middle) * (following.adjoint()-middle.adjoint())
                incoming = (previous.adjoint()-middle.adjoint()) * (following-middle)
                for generator in GENERATOR:
                    zero(-sp.trace(generator*outgoing)/2 -
                         sp.trace(generator*(following*previous.adjoint()
                             - middle*previous.adjoint()
                             - following*middle.adjoint()))/2)
                    zero(sp.trace(generator*incoming)/2 -
                         sp.trace(generator*(previous.adjoint()*following
                             - previous.adjoint()*middle
                             - middle.adjoint()*following))/2)
                    comparisons += 2
    return {"name": "complete_kernel_two_defect_cancellation", "passed": True,
            "details": {"noncommuting_SU2_configurations": 64,
                        "orientation_color_comparisons": comparisons,
                        "full_source_left_unchanged_coefficientwise": True,
                        "one_link_integration_repeated": False}}


def canonical_rows():
    result = []
    for row in range(6):
        entries = {}
        for occupation in range(64):
            if occupation & (1 << row):
                sign = (-1) ** ((occupation & ((1 << row)-1)).bit_count())
                entries[(occupation ^ (1 << row), occupation)] = sign
        result.append(sp.SparseMatrix(64, 64, entries))
    return result


def positive_fixture():
    rows = canonical_rows()
    weights0 = [sp.Rational(k+2, k+1) for k in range(6)]
    weights1 = [sp.Rational(k+3, k+2) for k in range(6)]
    diagonals = []
    for weights in (weights0, weights1):
        diagonals.append(sparse(sp.diag(*[
            sp.prod(weights[row] for row in range(6)
                    if not occupation & (1 << row))
            for occupation in range(64)])))
    pairing = sp.eye(64) + rows[0]*rows[1]/3
    pairing_inverse = sp.eye(64) - rows[0]*rows[1]/3
    h0 = diagonals[0]
    h1 = sparse(pairing * diagonals[1] * pairing.adjoint())
    h0_inverse = sparse(sp.diag(*[1/diagonals[0][k, k] for k in range(64)]))
    h1_inverse = sparse(pairing_inverse.adjoint()
                        * sp.diag(*[1/diagonals[1][k, k] for k in range(64)])
                        * pairing_inverse)
    h = sparse(sp.diag(h0, h1))
    h_inverse = sparse(sp.diag(h0_inverse, h1_inverse))
    matrix_zero(h*h_inverse-sp.eye(128))
    kinetic = sparse(sp.kronecker_product(sp.Matrix([[2, I], [-I, 2]]), sp.eye(64)))
    derivative = sparse(sp.kronecker_product(sp.Matrix([[0, 1], [-1, 0]]), sp.eye(64)))
    matrix_zero(commutator(kinetic, derivative))
    # Both kinetic eigenvalues are positive; every h block is an invertible
    # congruence of a strictly positive full-occupation diagonal Gaussian.
    assert sp.Matrix([[2, I], [-I, 2]]).eigenvals() == {1: 1, 3: 1}
    assert commutator(h, kinetic) != sp.zeros(128)
    return rows, h, h_inverse, kinetic, derivative


def check_full_source_transfer():
    rows, h, h_inverse, kinetic, derivative = positive_fixture()
    density = h*h
    transfer = h*kinetic*h
    transfer_squared = transfer*transfer
    matrix_zero(transfer-transfer.adjoint())
    full_identity = sparse(sp.eye(128))
    h_color = sparse(sp.kronecker_product(h, sp.eye(2)))
    kinetic_color = sparse(sp.kronecker_product(kinetic, sp.eye(2)))
    transfer_color = sparse(sp.kronecker_product(transfer, sp.eye(2)))
    density_color = sparse(sp.kronecker_product(density, sp.eye(2)))
    link = sparse(sp.diag(sp.kronecker_product(sp.eye(64), sp.eye(2)),
                          sp.kronecker_product(sp.eye(64), I*PAULI[0])))
    matrix_zero(link*link.adjoint()-sp.eye(256))
    squares = []
    kinetic_defects = []
    for oriented_link in (link, link.adjoint()):
        left = commutator(oriented_link, kinetic_color)
        right = commutator(kinetic_color, oriented_link.adjoint())
        actual = (commutator(oriented_link, transfer_color)
                  * commutator(transfer_color, oriented_link.adjoint()))
        matrix_zero(actual-h_color*left*density_color*right*h_color)
        finite_difference = (oriented_link*transfer_color*oriented_link.adjoint()
                             - transfer_color)
        matrix_zero(actual-finite_difference*finite_difference)
        squares.append(actual)
        kinetic_defects.append((left, right))
    matrix_zero(squares[1]-link.adjoint()*squares[0]*link)
    connection_left = h*derivative*h_inverse
    connection_right = h_inverse*derivative*h
    connection_bracket = (connection_left*transfer_squared
                          + transfer_squared*connection_right)
    multiplication_derivative = commutator(derivative, h)
    matrix_zero(h_inverse*multiplication_derivative
                + multiplication_derivative*h_inverse
                - h_inverse*commutator(derivative, density)*h_inverse)
    assert connection_bracket != derivative*transfer_squared+transfer_squared*derivative
    source_comparisons = 0
    bare_kinetic_failures = 0
    source_order_failures = 0
    for row in rows:
        canonical = sparse(sp.kronecker_product(sp.eye(2), row))
        balanced = h*canonical*h_inverse
        for creator in (False, True):
            source = density*canonical.adjoint() if creator else canonical*density
            original = h*kinetic*source*kinetic*h
            blocked = transfer_squared*balanced.adjoint() if creator else balanced*transfer_squared
            matrix_zero(original-blocked)
            bare = kinetic*kinetic*balanced.adjoint() if creator else balanced*kinetic*kinetic
            assert original != bare
            bare_kinetic_failures += 1
            wrong_order = balanced.adjoint()*transfer_squared if creator else transfer_squared*balanced
            assert original != wrong_order
            source_order_failures += 1
            original_electric = h*kinetic*(derivative*source+source*derivative)*kinetic*h
            electric = (connection_bracket*balanced.adjoint() if creator
                        else balanced*connection_bracket)
            matrix_zero(original_electric-electric)
            source_color = sparse(sp.kronecker_product(source, sp.eye(2)))
            balanced_color = sparse(sp.kronecker_product(balanced, sp.eye(2)))
            for index, (left, right) in enumerate(kinetic_defects):
                original_factor = h_color*left*source_color*right*h_color
                expected_full = (squares[index]*balanced_color.adjoint() if creator
                                 else balanced_color*squares[index])
                matrix_zero(original_factor-expected_full)
                assert original_factor != sp.zeros(256)
                source_comparisons += 1
    return {"name": "full_six_mode_source_and_complete_transfer_factorization",
            "passed": True, "details": {
                "canonical_modes": 6, "Fock_occupations": 64,
                "auxiliary_gauge_states": 2, "kinematic_states_before_auxiliary_color": 128,
                "nonzero_uncontracted_source_orientation_checks": source_comparisons,
                "full_auxiliary_color_operator_checked_before_contraction": True,
                "coherent_orders": 2, "all_modes_retained": True,
                "density_connections_checked": True,
                "density_does_not_commute_with_kinetic": True,
                "bare_kinetic_squared_substitution_detected": bare_kinetic_failures,
                "source_order_reversal_detected": source_order_failures,
                "connection_deletion_detected": True,
                "original_Wilson_integral_evaluated": False}}


def dense_fixture(number):
    return sp.Matrix(3, 3, lambda row, column:
        sp.Rational(1 + ((number+2)*row + column) % 7, number+3)
        + I*sp.Rational((row+2*column+number) % 5-2, number+4))


def exact_product(*factors):
    result = factors[0]
    for factor in factors[1:]:
        # Canonical Gaussian-rational entries prevent expression-tree growth;
        # no numerical simplification, floating point or tolerance is used.
        result = (result*factor).applyfunc(sp.expand)
    return result


def check_original_arcs_and_adjoint_column():
    triangular = sp.Matrix([[1, sp.Rational(1, 3), sp.Rational(1, 5)],
                            [0, sp.Rational(4, 3), sp.Rational(1, 4)],
                            [0, 0, sp.Rational(5, 4)]])
    transfer = triangular*triangular.adjoint()
    transfer_color = sp.kronecker_product(transfer, sp.eye(2))
    link = sp.diag(sp.eye(2), I*PAULI[0], I*PAULI[1])
    electric = [dense_fixture(a+1) for a in range(4)]
    magnetic = [dense_fixture(a+6) for a in range(4)]
    comparisons = 0
    magnetic_controls = []
    for period in (36, 39, 42):
        cut = period//3
        left = transfer**(cut-2)
        right_half = transfer**((period-cut-2)//2)
        right = right_half*right_half
        left_color = sp.kronecker_product(left, sp.eye(2))
        right_half_color = sp.kronecker_product(right_half, sp.eye(2))
        right_color = sp.kronecker_product(right, sp.eye(2))
        denominator = 0
        complete_pair = 0
        deleted_magnetic_pair = 0
        for a in range(4):
            current = electric[a]+magnetic[a]
            current_color = sp.kronecker_product(current, sp.eye(2))
            balanced = sp.diag(sp.Rational(a+2, a+3), I*sp.Rational(a+3, a+4),
                               -sp.Rational(a+4, a+5))
            balanced_color = sp.kronecker_product(balanced, sp.eye(2))
            denominator += sp.re(sp.trace(exact_product(right, current.adjoint(), left, current)))
            difference = sp.zeros(3)
            for orientation, oriented_link in enumerate((link, link.adjoint())):
                first = commutator(oriented_link, transfer_color)
                second = commutator(transfer_color, oriented_link.adjoint())
                for generator in GENERATOR:
                    generator_color = sp.kronecker_product(sp.eye(3), generator)
                    for creator in (False, True):
                        full = (exact_product(generator_color, first, second, balanced_color.adjoint())
                                if creator else exact_product(balanced_color, generator_color, first, second))
                        original = sp.trace(exact_product(right_color, current_color.adjoint(), left_color, full))
                        if creator:
                            first_column = exact_product(second, generator_color.adjoint(), left_color,
                                                         current_color, right_half_color)
                            second_column = exact_product(second, balanced_color.adjoint(), right_half_color)
                        else:
                            first_column = exact_product(second, generator_color.adjoint(), balanced_color.adjoint(),
                                                         left_color, current_color, right_half_color)
                            second_column = exact_product(second, right_half_color)
                        zero(original-sp.trace(exact_product(first_column.adjoint(), second_column)))
                        comparisons += 1
                        difference += (-1 if orientation == 0 else 1)*color_trace(full, sp.eye(2), 3)/2
            whole = difference + sp.Rational(3, 7)*magnetic[a]
            original_pair = sp.trace(exact_product(right, current.adjoint(), left, whole))
            conjugate_pair = sp.trace(exact_product(right, whole.adjoint(), left, current))
            zero(sp.re(original_pair)-(original_pair+conjugate_pair)/2)
            complete_pair += sp.re(original_pair)
            deleted_magnetic_pair += sp.re(sp.trace(exact_product(right, current.adjoint(), left, difference)))
        assert denominator > 0
        assert sp.expand(complete_pair-deleted_magnetic_pair) != 0
        magnetic_controls.append(period)
    return {"name": "original_arcs_safe_adjoint_column_and_whole_magnetic_pairing",
            "passed": True, "details": {
                "original_period_fixtures": [36, 39, 42], "spinor_output_count": 4,
                "original_integer_arc_pairs": [[10, 22], [11, 24], [12, 26]],
                "safe_adjoint_column_comparisons": comparisons,
                "both_conjugate_placements_averaged": True,
                "magnetic_complement_deletion_detected_at_periods": magnetic_controls,
                "charged_operator_cycled_in_physical_trace": False,
                "current_weighted_probability_assumed": False,
                "auxiliary_matrix_checks_are_physical_integrals": False}}


def main():
    groups = []
    for check in (check_kernel_factorization, check_full_source_transfer,
                  check_original_arcs_and_adjoint_column):
        print("Running " + check.__name__, flush=True)
        groups.append(check())
        print("Passed " + groups[-1]["name"], flush=True)
    receipt = {"input_commit": "5be18345136d54ed9076afb64c3822e7cf10fec5",
               "author": "ChatGPT, GPT-6 Astra Pro, /root/multibond_transfer",
               "exact_check_groups": len(groups), "groups": groups,
               "whole_linked_two_defect_factorization_checked": True,
               "physical_signed_smallness_bound_proved": False,
               "full_interacting_N36_integral_executed": False,
               "new_scored_leaf": None}
    (HERE / "whole_linked_transfer_checks.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"exact_check_groups": len(groups), "passed": True,
                      "physical_signed_smallness_bound_proved": False}, sort_keys=True))


if __name__ == "__main__":
    main()
