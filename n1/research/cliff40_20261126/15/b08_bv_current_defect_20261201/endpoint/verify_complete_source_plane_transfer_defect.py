#!/usr/bin/env python3
"""Exact complete source-plane and independent-history transfer defects.

The complete ordered four-spinor seed arrays are reused, with attribution,
from b08_bv_signed_overlap_20261201/mass/
verify_current_recurrence_and_determinant.py at input 38a2fa6955acf2749efdc01bd12a8e0d4ea0123f.
The new checks evaluate complete two-source and tensor Gram matrices and
their critical transfer/centered-response identities. These are auxiliary
algebra fixtures, not physical transfer eigenvalues or Haar evaluations.
"""

import argparse
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


def exact_product(left, right):
    return (DomainMatrix.from_Matrix(left.applyfunc(sp.expand)).convert_to(QQ_I)
            .matmul(DomainMatrix.from_Matrix(right.applyfunc(sp.expand))
                    .convert_to(QQ_I)).to_Matrix())


def gram_matrix(left, right=None):
    return exact_product(left.H, left if right is None else right)


def equal(left, right):
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        difference = left - right
        assert all(sp.cancel(x) == 0 for x in difference)
    else:
        assert sp.cancel(sp.expand(left - right)) == 0


def positive_definite(matrix):
    equal(matrix, matrix.H)
    for size in range(1, matrix.rows + 1):
        determinant = (DomainMatrix.from_Matrix(matrix[:size, :size].applyfunc(sp.expand))
                       .convert_to(QQ_I).det())
        assert QQ_I.to_sympy(determinant) > 0


def full_state_group():
    I = sp.I
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    reverse_spin = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                              [0, 0, 0, -1], [0, 0, 1, 0]])
    equal(gamma0.H, gamma0)
    equal(gamma0 * gamma0, sp.eye(4))
    equal(reverse_spin.H * reverse_spin, sp.eye(4))
    equal(reverse_spin * gamma0, -gamma0 * reverse_spin)
    seeds = [
        (0, sp.Rational(9, 16), sp.Rational(1, 4),
         sp.Matrix([1 + I, 2 - I, -1 + 2 * I, 3]),
         sp.Matrix([2 - I, -1, 1 + I, 2 * I])),
        (1, sp.Rational(16, 25), sp.Rational(1, 25),
         sp.Matrix([2, 1 + I, -3 + I, 1 - 2 * I]),
         sp.Matrix([-1 + I, 2, I, -2 - I])),
        (-1, sp.Rational(25, 36), sp.Rational(4, 9),
         sp.Matrix([1 - I, -2 + I, 1 + 3 * I, 2]),
         sp.Matrix([2, -I, -1 + I, 3 - I])),
        (2, sp.Rational(9, 25), sp.Rational(1, 25),
         sp.zeros(4, 1), sp.Matrix([1 + I, 2 - I, 3, -2 * I])),
        (0, sp.Rational(4, 25), sp.Rational(4, 25),
         sp.Matrix([1, 2 * I, -1 + I, 2 - I]),
         sp.Matrix([I, 1 - I, 2, -1 + I])),
    ]
    ordered = []
    for momentum, left, right, current, electric in seeds:
        ordered.append((momentum, left, right, current, electric))
        ordered.append((momentum, right, left,
                        reverse_spin * current.conjugate(),
                        reverse_spin * electric.conjugate()))

    ratio = sp.Rational(2593, 2592)
    slope = (ratio - 1 / ratio) / 2
    average = (ratio + 1 / ratio) / 2
    epsilon = sp.Rational(576, 25)
    # epsilon=(5-1/5)^2, so the exact square-root factors are rational.
    response_bound = average * sp.Rational(312, 25) + slope * sp.Rational(288, 25)
    equal(response_bound,
          average * sp.sqrt(epsilon + epsilon**2 / 4) + slope * epsilon / 2)

    for _, left, right, _, _ in ordered:
        shifted = ratio * right / left
        assert 0 <= shifted + 1 / shifted - 2 < epsilon

    result = []
    for N in (36, 39, 42, 45):
        t = N // 3
        divisor = N**3 * sp.Rational(17, 11)

        def amplitude(time):
            blocks = []
            for _, left, right, current, electric in ordered:
                weight = sp.sqrt(left)**(time - 2) * sp.sqrt(right)**(N - time - 2)
                blocks.append(weight * sp.Matrix.hstack(electric, current - electric))
            return sp.Matrix.vstack(*blocks)

        def gamma_action(matrix):
            assert matrix.rows == 4 * len(ordered)
            return sp.Matrix.vstack(*[
                gamma0 * matrix[4 * k:4 * k + 4, :]
                for k in range(len(ordered))
            ])

        unshifted = amplitude(t)
        forward = amplitude(t + 1)
        backward = amplitude(t - 1)
        gram = gram_matrix(unshifted)
        forward_gram = gram_matrix(forward)
        backward_gram = gram_matrix(backward)
        equal(gram_matrix(forward, backward), gram)
        equal(gram_matrix(backward, forward), gram)
        positive_definite(gram)

        # The actual critical difference is this column divided by sqrt(ratio).
        difference = ratio * forward - backward
        arithmetic_average = ratio * forward + backward
        defect = gram_matrix(difference) / ratio
        equal(defect, ratio * forward_gram + backward_gram / ratio - 2 * gram)
        equal(gram_matrix(arithmetic_average) / (4 * ratio),
              gram + defect / 4)
        positive_definite(epsilon * gram - defect)
        assert defect != ratio * forward_gram + backward_gram / ratio - gram

        # Independent complete histories: all 10x10 rows and 4x4 spinor outputs.
        forward_tensor = sp.kronecker_product(forward, forward)
        backward_tensor = sp.kronecker_product(backward, backward)
        unshifted_tensor = sp.kronecker_product(unshifted, unshifted)
        tensor_difference = ratio * forward_tensor - backward_tensor / ratio
        tensor_gram = sp.kronecker_product(gram, gram)
        tensor_defect = gram_matrix(tensor_difference)
        equal(gram_matrix(unshifted_tensor), tensor_gram)
        equal(gram_matrix(forward_tensor, backward_tensor), tensor_gram)
        equal(tensor_defect,
              ratio**2 * sp.kronecker_product(forward_gram, forward_gram)
              + sp.kronecker_product(backward_gram, backward_gram) / ratio**2
              - 2 * tensor_gram)
        tensor_margin = epsilon * (4 + epsilon) * tensor_gram - tensor_defect
        positive_definite(tensor_margin)

        exchange_difference = (sp.kronecker_product(forward, backward)
                               - sp.kronecker_product(backward, forward))
        exchange_defect = gram_matrix(exchange_difference)
        equal(exchange_defect,
              sp.kronecker_product(forward_gram, backward_gram)
              + sp.kronecker_product(backward_gram, forward_gram) - 2 * tensor_gram)
        positive_definite(epsilon * (4 + epsilon) * tensor_gram - exchange_defect)

        coefficients = sp.Matrix([
            1 + I / N, N**2 - I,
            sp.Rational(1, N) + I / N**3, -1 + 2 * I * N,
        ])
        assert (coefficients[0] * coefficients[3]
                - coefficients[1] * coefficients[2]) != 0
        full_vector = exact_product(tensor_difference, coefficients)
        equal(gram_matrix(full_vector)[0],
              (coefficients.H * tensor_defect * coefficients)[0])
        assert sp.simplify((coefficients.H * tensor_margin * coefficients)[0]) > 0

        # Same-history replacement is detected even though each retained row is complete.
        same_history_gram = sp.zeros(4)
        for row in range(len(ordered)):
            block = unshifted[4 * row:4 * row + 4, :]
            block_gram = gram_matrix(block)
            same_history_gram += sp.kronecker_product(block_gram, block_gram)
        assert same_history_gram != tensor_gram

        # Both ordinary and full gamma-zero centered response identities.
        response_column = forward + ratio * backward
        centered = (forward_gram - backward_gram) / 2
        gamma_gram = gram_matrix(unshifted, gamma_action(unshifted))
        gamma_centered = (gram_matrix(forward, gamma_action(forward))
                          - gram_matrix(backward, gamma_action(backward))) / 2
        response_error = centered + slope * gram
        gamma_error = gamma_centered + slope * gamma_gram
        equal(gram_matrix(response_column, difference) / (2 * ratio), response_error)
        equal(gram_matrix(response_column, gamma_action(difference)) / (2 * ratio), gamma_error)
        for error in (response_error, gamma_error):
            positive_definite(response_bound * gram - error)
            positive_definite(response_bound * gram + error)

        full = sp.Matrix([1, 1])
        electric = sp.Matrix([1, 0])

        def scalar(matrix, left, right):
            return sp.expand(sp.re((left.H * matrix * right)[0])) / divisor

        c2 = scalar(gram, full, full)
        c1 = scalar(gamma_gram, full, full)
        electric_square = scalar(gram, electric, electric)
        ordinary_mixed = scalar(gram, full, electric)
        gamma_mixed = scalar(gamma_gram, full, electric)
        d2 = scalar(centered, full, full)
        d1 = scalar(gamma_centered, full, full)
        tau1 = scalar(centered, full, electric)
        tau2 = scalar(gamma_centered, full, electric)
        numerator = d1 * tau1 - d2 * tau2
        determinant = c1 * tau2 - c2 * tau1
        numerator_reference = slope**2 * (c1 * ordinary_mixed - c2 * gamma_mixed)
        determinant_reference = slope * (c2 * ordinary_mixed - c1 * gamma_mixed)
        common_square = c2**3 * electric_square
        numerator_bound = 2 * response_bound * (2 * slope + response_bound)
        determinant_bound = 2 * response_bound
        assert (numerator - numerator_reference)**2 <= numerator_bound**2 * common_square
        assert (determinant - determinant_reference)**2 <= determinant_bound**2 * common_square
        assert c2 > 0 and electric_square > 0

        result.append({
            "N": N, "t": t,
            "complete_ordered_rows": len(ordered),
            "complete_spinor_outputs": 4,
            "distinct_common_momenta": len(set(row[0] for row in ordered)),
            "one_history_amplitude_shape": list(unshifted.shape),
            "two_history_amplitude_shape": list(unshifted_tensor.shape),
            "full_source_gram_entries": 4,
            "full_tensor_gram_entries": 16,
            "both_simultaneous_and_opposite_history_shifts": True,
            "both_arcs_and_equal_gap_rows_retained": True,
            "nonfactorized_cutoff_dependent_complex_coefficients": True,
            "same_history_substitution_detected": True,
            "critical_cross_term_deletion_detected": True,
            "ordinary_and_gamma_zero_response_bounds": True,
            "original_numerator_and_determinant_error_bounds": True,
        })
    return result


def sharp_scalar_group():
    x = sp.symbols("x", positive=True)
    ratio = sp.symbols("ratio", positive=True)
    difference = x - 1 / x
    average = (x + 1 / x) / 2
    equal((x**2 - x**-2)**2, difference**2 * (4 + difference**2))
    equal(average**2, 1 + difference**2 / 4)
    centered_error = (x**2 / ratio - ratio / x**2) / 2 + (ratio - 1 / ratio) / 2
    equal(centered_error,
          (ratio + 1 / ratio) * average * difference / 2
          - (ratio - 1 / ratio) * difference**2 / 4)
    epsilon = sp.Rational(9, 4)
    equal(((x**2 - x**-2)**2).subs(x, 2), epsilon * (4 + epsilon))
    physical_ratio = sp.Rational(2593, 2592)
    slope = (physical_ratio - 1 / physical_ratio) / 2
    hyperbolic_average = (physical_ratio + 1 / physical_ratio) / 2
    equal(slope, sp.Rational(5185, 13442112))
    equal(hyperbolic_average, sp.Rational(13442113, 13442112))
    scalar_error = centered_error.subs({x: sp.Rational(1, 2), ratio: physical_ratio})
    assert scalar_error < 0
    equal(-scalar_error,
          hyperbolic_average * sp.sqrt(epsilon + epsilon**2 / 4) + slope * epsilon / 2)
    return {
        "one_history_defect": "(x-x^(-1))^2",
        "sharp_two_history_coefficient": "epsilon*(4+epsilon)",
        "sharp_centered_response_coefficient":
            "13442113/13442112*sqrt(epsilon+epsilon^2/4)+5185/26884224*epsilon",
        "tensor_equality_at_x_2_epsilon_9_over_4": True,
        "opposite_history_equality_at_x_2_and_1_over_2": True,
        "response_equality_at_x_1_over_2_epsilon_9_over_4": True,
        "physical_frequency_rational_constants": True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = {
        "status": "passed", "primary_exact_groups": 2,
        "complete_source_and_independent_history_group": full_state_group(),
        "sharp_scalar_comparison_group": sharp_scalar_group(),
        "physical_Haar_integral_evaluated": False,
        "physical_signed_insertion_comparison_proved": False,
        "physical_endpoint_supplier_established": False,
        "new_completion_credit": 0,
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        Path(__file__).with_name("complete_source_plane_transfer_defect_receipt.json").write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
