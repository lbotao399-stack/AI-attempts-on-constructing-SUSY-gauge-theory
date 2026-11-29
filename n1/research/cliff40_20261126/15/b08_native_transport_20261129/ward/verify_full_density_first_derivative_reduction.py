#!/usr/bin/env python3
"""Exact finite checks for the complete native-kernel first-derivative reduction.

This is algebraic verification of the stated identities, not an evaluation
of the interacting gauge integral or a proof of its missing relative bound.
Human operator: Li Botao. Author: GPT-6 Astra Pro, /root/native_ward_match.
"""

from pathlib import Path
import hashlib
import json
import sympy as sp


HERE = Path(__file__).resolve().parent
TASK = HERE.parents[1]
INPUT = "3d430b5561cab427eca7bbcd63b22c6b84837241"
INPUTS = {
    "b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md":
        "029cd2c0d6b92a09a9e94df3f680bc0b4776e51885f19d13edbc3b4fb9ff6e78",
    "b08_current_transport_20261129/exact_kinetic_placement.md":
        "e9f8d1749b1fddeccd31f37e01eeb3f70a2318e54cdce45e8b77e759cabed920",
    "b08_ordered_current_20261129/physical/inputs/current_and_ward.md":
        "9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9",
    "b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md":
        "1fec807efe643cbd79644f564f2e6354aa1089f536d3b9082c19aa7e597f38cc",
    "b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md":
        "2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3",
}


def zero(expression):
    assert sp.simplify(sp.expand(expression)) == 0


def zero_matrix(matrix):
    for entry in matrix:
        zero(entry)


def generators():
    return (
        -sp.I * sp.Matrix([[0, 1], [1, 0]]) / 2,
        -sp.I * sp.Matrix([[0, -sp.I], [sp.I, 0]]) / 2,
        -sp.I * sp.Matrix([[1, 0], [0, -1]]) / 2,
    )


def check_complete_matrix_and_bond_gradient_identities():
    color = generators()
    first = sp.Matrix(2, 2, sp.symbols("first0:4"))
    second = sp.Matrix(2, 2, sp.symbols("second0:4"))
    zero(
        sum(sp.trace(t * first) * sp.trace(t * second) for t in color)
        + sp.trace(first * second) / 2
        - sp.trace(first) * sp.trace(second) / 4
    )
    zero_matrix(sum((t * t for t in color), sp.zeros(2)) + 3 * sp.eye(2) / 4)
    scalar = sp.trace(first + second) / 2
    checks = 0
    for outgoing in (True, False):
        long_step = second * first if outgoing else first * second
        for source_color in range(3):
            tj = color[source_color]
            adjacent = sp.trace(tj * (first + second))
            long_trace = sp.trace(tj * long_step)
            cross = 0
            second_derivative = 0
            for tk in color:
                if outgoing:
                    first_derivative = tk * first
                    second_first_derivative = -second * tk
                    first_second_derivative = tk * tk * first
                    second_second_derivative = second * tk * tk
                else:
                    first_derivative = first * tk
                    second_first_derivative = -tk * second
                    first_second_derivative = first * tk * tk
                    second_second_derivative = tk * tk * second
                scalar_derivative = sp.trace(first_derivative + second_first_derivative) / 2
                adjacent_derivative = sp.trace(tj * (first_derivative + second_first_derivative))
                cross += scalar_derivative * adjacent_derivative
                second_derivative += sp.trace(tj * (first_second_derivative + second_second_derivative))
            zero(second_derivative + 3 * adjacent / 4)
            zero(cross - (2 * long_trace - scalar * adjacent) / 4)
            checks += 1

    # An actual noncommuting SU(2) pair fixes the two different long orders.
    q1 = -2 * color[0]
    q2 = -2 * color[1]
    assert sp.trace(color[2] * q2 * q1) == 1
    assert sp.trace(color[2] * q1 * q2) == -1
    # Antipodal endpoints give zero adjacent scalar but not a zero
    # adjacent curvature function. This checks the removable case only.
    q1 = -2 * color[2]
    q2 = q1
    zero(sp.trace(q1 + q2) / 2)
    zero(sp.trace(color[2] * q2 * q1))
    assert sp.trace(color[2] * (q1 + q2)) == 2
    return {
        "all_original_colors": 3,
        "bond_orientations": 2,
        "complete_cross_and_casimir_checks": checks,
        "noncommuting_long_order_values": ["1", "-1"],
        "antipodal_scalar_zero_adjacent_curvature_nonzero": True,
        "matrix_arguments_unrestricted": True,
    }


def check_entire_scalar_coefficients_and_zero_trace():
    scalar = sp.symbols("x", real=True)
    integration = sp.symbols("s", real=True)
    beta = sp.symbols("beta", positive=True)
    first = (scalar**2 - 2 * scalar + 2 - 2 * sp.exp(-scalar)) / scalar**3
    second = (scalar**3 - 3 * scalar**2 + 6 * scalar - 6 + 6 * sp.exp(-scalar)) / scalar**4
    zero(3 * first + scalar * second - 1)
    zero(sp.diff(first, scalar) + first - second)
    assert sp.limit(first, scalar, 0) == sp.Rational(1, 3)
    assert sp.limit(beta * second, scalar, 0) == beta / 4
    # Check the complete integrands before any endpoint division.
    exponential = sp.exp(-scalar * (1 - integration))
    zero(
        sp.diff(integration**3 * exponential, integration)
        - (3 * integration**2 + scalar * integration**3) * exponential
    )
    zero(
        sp.diff(integration**2 * exponential, scalar)
        + integration**2 * exponential
        - integration**3 * exponential
    )
    # Exact entire series follows from the beta integral:
    # integral_0^1 s^n (1-s)^k = n! k!/(n+k+1)!.
    for degree in (2, 3):
        for order in range(9):
            beta_integral = sp.integrate(
                integration**degree * (1 - integration)**order,
                (integration, 0, 1),
            )
            assert beta_integral == sp.factorial(degree) * sp.factorial(order) / sp.factorial(degree + order + 1)
    return {
        "scalar_total_derivative_identity": True,
        "scalar_shifted_derivative_identity": True,
        "removable_zero_values": ["1/3", "beta/4"],
        "entire_series_coefficients_checked_per_integral": 9,
        "physical_coupling_held_fixed": True,
    }


def check_ordered_divergence_and_native_sign():
    a, b, z, adjacent, long_trace, ratio = sp.symbols(
        "scalar_integral derivative_integral trace_sum adjacent long_trace bessel_ratio"
    )
    source, source_derivative, endpoint_left, endpoint_right = sp.symbols(
        "full_source full_source_derivative endpoint_left endpoint_right", commutative=False
    )
    # Insert the two exact Haar identities before the scalar identity.
    divergence = -3 * a * adjacent / 4 + b * (2 * long_trace - z * adjacent) / 4
    target_divergence = (2 * b * long_trace - adjacent) / 4
    zero(divergence - target_divergence - adjacent * (1 - 3 * a - z * b) / 4)
    # The integrated total derivative is zero:
    # (2 b h - g) M/4 + a (gradient g)(gradient M) = 0.
    replacement = 2 * b * long_trace * source + 4 * a * source_derivative
    zero((2 * b * long_trace * source - replacement) / 4 + a * source_derivative)
    native = (long_trace * source - ratio * replacement) / 2
    reduced = long_trace * (1 - 2 * ratio * b) * source / 2 - 2 * ratio * a * source_derivative
    zero(native - reduced)
    zero(endpoint_left * native * endpoint_right - endpoint_left * reduced * endpoint_right)
    zero(reduced.subs({long_trace: 0, a: sp.Rational(1, 3)}) + 2 * ratio * source_derivative / 3)
    # Deleting the full source derivative changes the identity unless
    # that complete derivative is independently known to vanish.
    deleted = long_trace * (1 - 2 * ratio * b) * source / 2
    zero(native - deleted + 2 * ratio * a * source_derivative)
    assert sp.expand(native - deleted) != 0
    return {
        "full_Haar_source_gradient_coefficient": "4",
        "native_total_gradient_coefficient": "-2 I2/I1",
        "both_endpoint_orders_unchanged": True,
        "deleting_density_derivative_rejected": True,
        "antipodal_total_gradient_coefficient": "-2 I2/(3 I1)",
    }


def check_full_source_orders_force_and_arcs():
    beta, potential, gauge_force = sp.symbols("beta v spatial_force", commutative=True)
    annihilator, creator, density, density_left, density_right = sp.symbols(
        "c c_dagger full_density left_density_derivative right_density_derivative",
        commutative=False,
    )
    for derivative in (density_left, density_right):
        complete = potential * derivative - beta * potential * gauge_force * density
        annihilator_product = (-beta * potential * gauge_force) * annihilator * density + potential * annihilator * derivative
        creator_product = (-beta * potential * gauge_force) * density * creator + potential * derivative * creator
        zero(annihilator_product - annihilator * complete)
        zero(creator_product - complete * creator)
        assert sp.expand(annihilator_product - complete * annihilator) != 0
        assert sp.expand(creator_product - creator * complete) != 0
    period, separation = sp.symbols("N t", integer=True, positive=True)
    zero((separation - 2) / 2 + 2 + (period - separation - 2) / 2 - period / 2)
    zero((period - separation - 2).subs(period, 3 * separation) / 2 - (separation - 1))
    assert sp.Rational(3, 1) * 12 == 36
    return {
        "full_coherent_source_orders": ["c^j F", "F c^{j dagger}"],
        "full_density_derivatives": ["L_e^k F", "R_b^k F"],
        "spatial_gauge_force_coefficient": "-beta",
        "wrong_source_reorderings_rejected": 4,
        "original_arcs": ["(t-2)/2", "(N-t-2)/2"],
        "no_inverse_transfer": True,
    }


def main():
    for relative, expected in INPUTS.items():
        assert hashlib.sha256((TASK / relative).read_bytes()).hexdigest() == expected, relative
    groups = [
        ("complete_matrix_and_bond_gradient_identities", check_complete_matrix_and_bond_gradient_identities),
        ("entire_scalar_coefficients_and_zero_trace", check_entire_scalar_coefficients_and_zero_trace),
        ("ordered_divergence_and_native_sign", check_ordered_divergence_and_native_sign),
        ("full_source_orders_force_and_arcs", check_full_source_orders_force_and_arcs),
    ]
    results = [{"name": name, "passed": True, "details": function()} for name, function in groups]
    proof = HERE / "full_density_first_derivative_reduction.md"
    receipt = {
        "input_commit": INPUT,
        "human_operator": "Li Botao",
        "actual_ai_system": "GPT-6 Astra Pro",
        "author": "/root/native_ward_match",
        "source_sha256": INPUTS,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "exact_check_groups": len(results),
        "results": results,
        "native_first_density_derivative_identity_proved": True,
        "native_relative_bound_proved": False,
        "physical_coupling_varied_in_scalar_integral": False,
        "actual_interacting_compact_integral_evaluated": False,
        "physical_mode_truncation": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
    }
    output = HERE / "full_density_first_derivative_checks.json"
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"passed": True, "exact_check_groups": len(results), "receipt": str(output), "native_relative_bound_proved": False}))


if __name__ == "__main__":
    main()
