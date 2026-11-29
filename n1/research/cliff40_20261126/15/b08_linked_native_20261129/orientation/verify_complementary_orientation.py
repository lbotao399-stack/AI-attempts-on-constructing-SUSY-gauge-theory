#!/usr/bin/env python3
"""Exact new linked-orientation/current-completion checks.

These finite calculations do not evaluate the physical signed integral.
The arbitrary-period identities and Bessel comparison are proved in the
companion manuscript; no native relative smallness is certified here.
"""

from pathlib import Path
import hashlib
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
I = sp.I
PAULI = [
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -I], [I, 0]]),
    sp.diag(1, -1),
]
GENERATOR = [-I * matrix / 2 for matrix in PAULI]
a = sp.symbols("a0:4", real=True)
b = sp.symbols("b0:4", real=True)
r = sp.Symbol("r", real=True)


def quaternion(values):
    return values[0] * sp.eye(2) + sum(
        (I * values[k + 1] * PAULI[k] for k in range(3)), sp.zeros(2)
    )


FIRST = quaternion(a)
SECOND = quaternion(b)
ADJACENT = FIRST + SECOND


def zero(expression):
    assert sp.expand(expression) == 0, sp.factor(expression)


def matrix_zero(matrix):
    for entry in matrix:
        zero(entry)


def adjoint(matrix):
    return sp.Matrix(3, 3, lambda j, k:
                     sp.expand(-2 * sp.trace(
                         GENERATOR[j] * matrix * GENERATOR[k] * matrix.adjoint())))


def rotations():
    values = [(sp.Integer(1), 0, 0, 0)]
    for k in range(3):
        value = [0, 0, 0, 0]
        value[k + 1] = 1
        values.append(tuple(value))
    for k in range(3):
        for sign in (-1, 1):
            value = [sp.Rational(3, 5), 0, 0, 0]
            value[k + 1] = sign * sp.Rational(4, 5)
            values.append(tuple(value))
    values.extend([
        (sp.Rational(1, 2),) * 4,
        (sp.Rational(1, 2), sp.Rational(-1, 2),
         sp.Rational(1, 2), sp.Rational(-1, 2)),
    ])
    return [quaternion(value) for value in values]


def check_orientation_pairing():
    symmetric = ((sp.trace(FIRST) / 2 - r) * SECOND
                 + (sp.trace(SECOND) / 2 - r) * FIRST)
    commutator = SECOND * FIRST - FIRST * SECOND
    symmetric_color = sp.Matrix([
        sp.trace(generator * symmetric) / 2 for generator in GENERATOR])
    commutator_color = sp.Matrix([
        sp.trace(generator * commutator) / 4 for generator in GENERATOR])
    outgoing_color = sp.Matrix([
        sp.trace(generator * (SECOND * FIRST - r * ADJACENT)) / 2
        for generator in GENERATOR])
    matrix_zero(outgoing_color - symmetric_color - commutator_color)
    comparisons = 0
    for central in rotations():
        matrix_zero(central.adjoint() * central - sp.eye(2))
        transport = adjoint(central)
        matrix_zero(transport.T * transport - sp.eye(3))
        incoming_color = sp.Matrix([
            sp.trace(generator * central.adjoint()
                     * (FIRST * SECOND - r * ADJACENT) * central) / 2
            for generator in GENERATOR])
        matrix_zero(incoming_color -
                    transport.T * (symmetric_color - commutator_color))
        original_adjacent_incoming = sp.Matrix([
            -sp.trace(generator * central.adjoint() * ADJACENT * central) / 2
            for generator in GENERATOR])
        paired_adjacent = sp.Matrix([
            -sp.trace(generator * ADJACENT) / 2 for generator in GENERATOR])
        matrix_zero(original_adjacent_incoming -
                    transport.T * paired_adjacent)
        comparisons += 6
    action = ((1 - sp.trace(FIRST) / 2) * SECOND
              + (1 - sp.trace(SECOND) / 2) * FIRST)
    matrix_zero(symmetric - ((1-r) * ADJACENT - action))
    # A source coefficient detects the indispensable endpoint difference.
    first_test, second_test = I * PAULI[0], I * PAULI[1]
    assert sp.trace(GENERATOR[2] * (first_test + second_test)) == 0
    assert sp.trace(GENERATOR[2] * second_test * first_test) == 1
    assert sp.trace(GENERATOR[2] * first_test * second_test) == -1
    return {
        "name": "complementary_orientations_and_full_source_coefficients",
        "passed": True,
        "details": {
            "arbitrary_quaternion_coefficients": 8,
            "exact_central_link_rotations": 12,
            "original_endpoint_coefficient_comparisons": comparisons,
            "all_original_colors": 3,
            "original_spinor_indices_unchanged": True,
            "coefficient_identity_applies_to_every_full_Fock_source_entry": True,
            "deleting_covariant_endpoint_difference_detected": True,
        },
    }


def check_source_contacts():
    transported_fields = sp.symbols("eta0:3")
    incoming_fields = sp.symbols("lambda0:3")
    force = sp.symbols("force0:3")
    transported = sum(
        (transported_fields[j] * GENERATOR[j] for j in range(3)), sp.zeros(2))
    incoming = sum(
        (incoming_fields[j] * GENERATOR[j] for j in range(3)), sp.zeros(2))
    gradients = [
        generator * FIRST - SECOND * generator for generator in GENERATOR
    ]
    contacts = [
        generator * transported - transported * generator
        for generator in GENERATOR
    ]
    first_contact = sum(
        sp.trace(gradient) * sp.trace(ADJACENT * contact) / 2
        for gradient, contact in zip(gradients, contacts)
    )
    second_contact = sum(
        sp.trace(gradient * contact)
        for gradient, contact in zip(gradients, contacts)
    )
    zero(first_contact -
         sp.trace((FIRST * SECOND - SECOND * FIRST) * transported) / 2)
    zero(second_contact - sp.trace(ADJACENT * transported))
    source_laplacian = sum(
        (generator * contact - contact * generator
         for generator, contact in zip(GENERATOR, contacts)), sp.zeros(2))
    matrix_zero(source_laplacian + 2 * transported)
    full_laplacian = (
        -sp.Rational(3, 4) * sp.trace(ADJACENT * transported)
        + 2 * second_contact
        + sp.trace(ADJACENT * source_laplacian)
    )
    zero(full_laplacian + sp.Rational(3, 4) *
         sp.trace(ADJACENT * transported))
    derivative_comparisons = 0
    for central in rotations():
        transport = adjoint(central)
        transported_actual = central * incoming * central.adjoint()
        incoming_first = central.adjoint() * FIRST * central
        incoming_second = central.adjoint() * SECOND * central
        original = sum(
            sp.trace((incoming_first * GENERATOR[k]
                      - GENERATOR[k] * incoming_second) * incoming)
            * sum(transport[l, k] * force[l] for l in range(3))
            for k in range(3)
        )
        paired = sum(
            force[l] * sp.trace(
                gradients[l] * transported_actual
                + ADJACENT * (
                    GENERATOR[l] * transported_actual
                    - transported_actual * GENERATOR[l]))
            for l in range(3)
        )
        zero(original - paired)
        derivative_comparisons += 1
    # The retained contact is nonzero at a concrete full-color coefficient.
    substitutions = {
        a[0]: 0, a[1]: 1, a[2]: 0, a[3]: 0,
        b[0]: 0, b[1]: 0, b[2]: 1, b[3]: 0,
        transported_fields[0]: 0, transported_fields[1]: 0,
        transported_fields[2]: 1,
    }
    assert sp.expand(first_contact).subs(substitutions) == -1
    return {
        "name": "transported_source_contact_and_linked_long_order",
        "passed": True,
        "details": {
            "full_generator_sum": 3,
            "right_to_left_complete_force_checks": derivative_comparisons,
            "commutator_contact_sign": "+(AB-BA)/2",
            "mixed_derivative_coefficient": "1",
            "adjoint_source_Casimir": "-2",
            "resulting_incoming_adjacent_Casimir": "-3/4",
            "freezing_transport_contact_detected": True,
            "complete_fermionic_force_removed": False,
        },
    }


def check_bessel_comparison():
    beta = sp.Symbol("beta", positive=True)
    i1, i2 = sp.symbols("I1 I2", positive=True)
    derivative = ((i1-2*i2/beta)*i1 - i2*(i2+i1/beta)) / i1**2
    zero(derivative - (1 - 3*i2/(beta*i1) - (i2/i1)**2))
    ordinary_equation = 1 - 3*r/beta - r**2
    upper_crossing = sp.factor(ordinary_equation.subs(r, 1))
    assert upper_crossing == -3/beta and upper_crossing.is_negative
    lower_barrier = 1 - sp.Rational(3, 2)/beta
    crossing_difference = sp.factor(
        ordinary_equation.subs(r, lower_barrier)
        - sp.diff(lower_barrier, beta))
    assert crossing_difference == 3/(4*beta**2)
    assert crossing_difference.is_positive
    assert lower_barrier.subs(beta, sp.Rational(3, 2)) == 0
    series_i1 = sum((beta/2)**(2*n+1) /
                    (sp.factorial(n)*sp.factorial(n+1)) for n in range(10))
    series_i2 = sum((beta/2)**(2*n+2) /
                    (sp.factorial(n)*sp.factorial(n+2)) for n in range(10))
    ratio_series = sp.series(series_i2/series_i1, beta, 0, 16).removeO()
    assert ratio_series.coeff(beta, 1) == sp.Rational(1, 4)
    residual = sp.series(
        sp.diff(ratio_series, beta) -
        ordinary_equation.subs(r, ratio_series), beta, 0, 14
    ).removeO()
    zero(residual)
    period = sp.Symbol("N", positive=True)
    assert (sp.Rational(3, 2)/beta).subs(
        beta, 4*sp.log(period)) == 3/(8*sp.log(period))
    return {
        "name": "exact_Riccati_barriers_at_prescribed_coupling",
        "passed": True,
        "details": {
            "ratio_equation": "r'=1-3r/beta-r^2",
            "upper_first_crossing_derivative": "-3/beta",
            "lower_first_crossing_difference_derivative": "3/(4 beta^2)",
            "lower_comparison_start": "beta=3/2",
            "series_residual_orders_checked": list(range(14)),
            "scalar_interval_at_beta_N": "0 < 1-I2/I1 < 3/(8 log N)",
            "current_weighted_probability_inequality_used": False,
        },
    }


def matrix_fixture(number):
    return sp.Matrix(3, 3, lambda row, col:
                     sp.Rational(1 + ((number+2)*row + col) % 7, number+3)
                     + I*sp.Rational((row+2*col+number) % 5-2, number+4))


def inner(first, second):
    return sp.trace(first.adjoint() * second)


def check_full_current_completion():
    transfer_root = sp.diag(1, 2, 3)
    ratio = sp.Rational(5, 8)
    current_marks = []
    native_marks = []
    linked_marks = []
    magnetic_marks = []
    for spinor in range(4):
        electric = matrix_fixture(4*spinor+1)
        magnetic = matrix_fixture(4*spinor+2)
        action = matrix_fixture(4*spinor+3)
        commutator = matrix_fixture(4*spinor+4)
        current_marks.append(electric+magnetic)
        native_marks.append(-(1-ratio)*electric-action+commutator)
        linked_marks.append((1-ratio)*magnetic-action+commutator)
        magnetic_marks.append(magnetic)
        matrix_zero(native_marks[-1]+(1-ratio)*current_marks[-1]
                    -linked_marks[-1])
        assert electric*magnetic != magnetic*electric
    comparisons = 0
    for period in (36, 39, 42):
        time = period//3
        # T=(transfer_root)^2 implements both possibly half-integral powers
        # exactly, with no numerical square roots.
        left = transfer_root**(time-2)
        right = transfer_root**(period-time-2)
        current = [left*mark*right for mark in current_marks]
        native = [left*mark*right for mark in native_marks]
        linked = [left*mark*right for mark in linked_marks]
        magnetic = [left*mark*right for mark in magnetic_marks]
        denominator = sp.simplify(sum(inner(mark, mark) for mark in current))
        assert denominator.is_positive
        forward_native = sum(inner(c, n) for c, n in zip(current, native))
        reverse_native = sum(inner(n, c) for c, n in zip(current, native))
        forward_linked = sum(inner(c, n) for c, n in zip(current, linked))
        reverse_linked = sum(inner(n, c) for c, n in zip(current, linked))
        assert sp.simplify(reverse_native-sp.conjugate(forward_native)) == 0
        native_relative = sp.simplify((forward_native+reverse_native) /
                                     (2*denominator))
        linked_relative = sp.simplify((forward_linked+reverse_linked) /
                                     (2*denominator))
        assert sp.simplify(native_relative-linked_relative+1-ratio) == 0
        assert sp.simplify((forward_native+reverse_native -
                           forward_linked-reverse_linked)/denominator) \
            == -2*(1-ratio)
        omitted_magnetic_pair = sum(
            inner(c, b)+inner(b, c) for c, b in zip(current, magnetic))
        assert sp.simplify(omitted_magnetic_pair) != 0
        comparisons += 1
    return {
        "name": "complete_current_scalar_extraction_at_both_original_arcs",
        "passed": True,
        "details": {
            "exact_finite_matrix_periods": [36, 39, 42],
            "original_spinor_outputs": 4,
            "all_electric_magnetic_interference_retained": True,
            "coherent_source_operators_not_reordered": True,
            "two_conjugate_placements_factor": "1/2",
            "exact_normalized_scalar": "-(1-r)",
            "unaveraged_double_count_detected": True,
            "dropping_magnetic_complement_detected": True,
            "finite_sewing_checks": comparisons,
            "finite_matrices_are_physical_integral": False,
        },
    }


def main():
    results = [
        check_orientation_pairing(),
        check_source_contacts(),
        check_bessel_comparison(),
        check_full_current_completion(),
    ]
    proof = HERE / "complementary_orientation_current_completion.md"
    script = Path(__file__).resolve()
    receipt = {
        "human_operator": "Li Botao",
        "actual_ai_system": "GPT-6 Astra Pro",
        "author": "/root/linked_orientation",
        "scientific_input_commit": "aadf154f3f196d5ba04925707a48645b90bbc83a",
        "scientific_input_tree": "f6f28c28b150fcd827329b49a84d26d7659775fb",
        "exact_check_groups": len(results),
        "results": results,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "original_signed_whole_mark_comparison_proved": True,
        "linked_defect_current_relative_smallness_proved": False,
        "whole_native_current_relative_smallness_proved": False,
        "full_interacting_N36_integral_executed": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
        "scored_leaf": None,
    }
    output = HERE / "complementary_orientation_checks.json"
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    print(json.dumps({
        "passed": True, "exact_check_groups": len(results),
        "receipt": str(output),
        "whole_native_current_relative_smallness_proved": False,
    }))


if __name__ == "__main__":
    main()

