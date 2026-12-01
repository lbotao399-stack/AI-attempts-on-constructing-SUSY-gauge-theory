#!/usr/bin/env python3
"""Exact complete coefficient-Gram and residual-threshold checks.

The rational transfer arrays and complex four-spinors below are auxiliary
algebra fixtures. They do not evaluate the original Haar integral, its
Pfaffian, or physical transfer eigenvalues. All four output positions,
both thermal arcs, ordinary equal-gap rows, and independently paired
histories are retained. No physical source alignment is asserted.

There are exactly two primary check groups. The script is read-only
unless --write-receipt is supplied. Internal program variable names do
not introduce notation in the mathematical manuscript.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


def exact_zero(value):
    assert sp.cancel(sp.expand(value)) == 0


def exact_matrix_zero(matrix):
    for value in matrix:
        exact_zero(value)


def real_pair(left, right):
    return sp.expand(sp.re((left.conjugate().T * right)[0]))


def positive_semidefinite_two_by_two(matrix):
    assert matrix == matrix.T
    assert matrix[0, 0] >= 0
    assert matrix[1, 1] >= 0
    assert sp.cancel(matrix.det()) >= 0


def exact_symbolic_relative_gram_and_thresholds():
    G, h, c1, c2, k = sp.symbols("G h c1 c2 k", real=True)
    A = G**2-h**2
    W = G*c2+c1*h
    full = sp.Matrix([[G*(G*k-h**2), c1*(G*k-h**2)],
                      [c1*(G*k-h**2), c2**2*G+2*c1*c2*h+c1**2*k]])
    baseline = sp.Matrix([[G*A, c1*A],
                          [c1*A, G*(c2**2+c1**2)+2*c1*c2*h]])
    rank_one = sp.Matrix([[G**2, G*c1], [G*c1, c1**2]])
    exact_matrix_zero(full-baseline-(k-G)*rank_one)
    exact_zero(baseline.det()-A*W**2)
    exact_zero(rank_one.det())
    exact_matrix_zero(G*baseline/A-rank_one-sp.diag(0, W**2/A))
    factor = 1+G*(k-G)/A
    exact_matrix_zero(factor*baseline-full-(k-G)*sp.diag(0, W**2/A))
    exact_zero(full[0, 0]-factor*baseline[0, 0])
    exact_zero(full.det()-(G*k-h**2)*W**2)

    # Positive-symbol factorization checks the exact reciprocal threshold
    # and both factors without assuming that a thermal ratio alone
    # bounds the relative slope margin.
    margin, derivative, excess, reference_excess = sp.symbols(
        "margin derivative excess reference_excess", positive=True)
    coefficient_norm = derivative*(margin+derivative*excess)
    conservative = margin**2/coefficient_norm
    factor = 1+derivative*excess/margin
    exact_zero(conservative/(margin/derivative)-1/factor)
    exact_zero(1-conservative/(margin/derivative)
               -derivative*excess/(margin+derivative*excess))
    complete = (margin+reference_excess)**2/coefficient_norm
    normalized = complete/(margin/derivative)
    exact_zero(normalized-1/factor
               -reference_excess*(2*margin+reference_excess)
               /(margin*(margin+derivative*excess)))
    exact_zero(factor-normalized
               -(derivative*excess-reference_excess)
               *(2*margin+derivative*excess+reference_excess)
               /(margin*(margin+derivative*excess)))
    return {
        "rank_one_thermal_correction": True,
        "complete_baseline_determinant": True,
        "no_inverse_positive_diagonal_comparison_identity": True,
        "optimal_upper_factor_first_diagonal_equality": True,
        "complete_gram_determinant": True,
        "exact_reciprocal_conservative_threshold": True,
        "both_factorized_full_reference_threshold_differences": True,
    }


def exact_complete_spinor_midpoint_fixtures():
    I = sp.I
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    assert gamma0 == gamma0.conjugate().T
    assert gamma0*gamma0 == sp.eye(4)
    # Positive rational eigenvalues with square ratios allow every
    # hyperbolic expression to be compared in rational arithmetic,
    # including odd N and odd t. Momentum labels attach to whole rows.
    source_rows = [
        (0, sp.Rational(9, 25), sp.Rational(1, 25),
         sp.Matrix([1, 2+I, -1+I, 1-2*I]),
         sp.Matrix([I, 2, -1, 1+I])),
        (1, sp.Rational(16, 25), sp.Rational(4, 25),
         sp.Matrix([2-I, 1+3*I, 1+I, -2+I]),
         sp.Matrix([2, 1-I, I, -2])),
        (-1, sp.Rational(25, 36), sp.Rational(1, 36),
         sp.Matrix([1+2*I, -2+I, 3-I, 1+I]),
         sp.Matrix([1, 2*I, -3, 1])),
        (2, sp.Rational(9, 16), sp.Rational(1, 16),
         sp.zeros(4, 1), sp.Matrix([3, I, -2, 1+I])),
    ]
    equal_rows = [
        (0, sp.Rational(4, 25), sp.Matrix([1, 2*I, -1, I])),
        (1, sp.Rational(1, 9), sp.Matrix([I, 1, 2, 1-I])),
    ]
    output = []
    for N in (36, 39, 42, 45):
        t = N//3
        midpoint = N//2
        partition = sp.Rational(13, 7)
        normalization = N**3*partition
        c2zero = sum(r**(N-4)*real_pair(current, current)/normalization
                     for p, r, current in equal_rows)
        c2 = c2mid = c2mid_reflected = c2zero
        c1 = G = h = q = H = k = tau1 = tau2 = sp.Integer(0)
        direct_midpoint_excess = sp.Integer(0)
        wrong_c2 = c2zero
        wrong_c1 = wrong_tau1 = wrong_tau2 = sp.Integer(0)
        rows = []
        for p, r, s, current, electric in source_rows:
            assert 0 < s < r < 1
            magnetic = current-electric
            forward = r**(N-t-2)*s**(t-2)/normalization
            reverse = s**(N-t-2)*r**(t-2)/normalization
            sinh_gap = (r/s-s/r)/2
            ordinary = forward+reverse
            derivative = (forward-reverse)*sinh_gap
            gamma_weight = ordinary*sinh_gap
            coth = ordinary/(forward-reverse)
            norm = real_pair(current, current)
            gamma_contraction = real_pair(current, gamma0*current)
            assert norm >= abs(gamma_contraction)
            assert forward > reverse > 0
            assert derivative > 0
            assert coth > 1
            if norm:
                assert all(current[i] != 0 for i in range(4))
                assert gamma0*current != current
                assert gamma0*current != -current
            midpoint_forward = r**(N-midpoint-2)*s**(midpoint-2)/normalization
            midpoint_reverse = s**(N-midpoint-2)*r**(midpoint-2)/normalization
            midpoint_ordinary = midpoint_forward+midpoint_reverse
            reflected_time = N-midpoint
            reflected_ordinary = (r**(N-reflected_time-2)*s**(reflected_time-2)
                                  +s**(N-reflected_time-2)*r**(reflected_time-2))
            reflected_ordinary /= normalization
            exponent_half_gap = (r/s)**sp.Rational(t, 2)
            sinh_half_gap = (exponent_half_gap-1/exponent_half_gap)/2
            direct_excess = (2*(r*s)**sp.Rational(N-4, 2)*sinh_gap
                             /sinh_half_gap/normalization*norm)
            assert direct_excess.is_Rational
            exact_zero(direct_excess-derivative*(coth**2-1)*norm)
            exact_zero(midpoint_ordinary-reflected_ordinary)
            if norm:
                assert 0 < direct_excess < sp.Rational(2, t)*midpoint_ordinary*norm
            else:
                exact_zero(direct_excess)
            direct_midpoint_excess += direct_excess
            c2 += ordinary*norm
            c2mid += midpoint_ordinary*norm
            c2mid_reflected += reflected_ordinary*norm
            c1 -= (forward-reverse)*gamma_contraction
            G += derivative*norm
            q += derivative*gamma_contraction
            H += gamma_weight*norm
            h += gamma_weight*gamma_contraction
            k += derivative*coth**2*norm
            tau1 -= derivative*real_pair(current, electric)
            tau2 += gamma_weight*real_pair(current, gamma0*electric)
            wrong_c2 += forward*norm
            wrong_c1 -= forward*gamma_contraction
            wrong_tau1 -= forward*sinh_gap*real_pair(current, electric)
            wrong_tau2 += forward*sinh_gap*real_pair(current, gamma0*electric)
            rows.append({"p": p, "forward": forward, "reverse": reverse,
                         "sinh_gap": sinh_gap, "w": derivative, "coth": coth,
                         "norm": norm, "gamma": gamma_contraction,
                         "current": current, "electric": electric,
                         "magnetic": magnetic})

        assert c2 > abs(c1)
        assert c2 > c2mid > c2zero > 0
        exact_zero(c2mid-c2mid_reflected)
        assert G > abs(h)
        A = G**2-h**2
        W = c1*h+c2*G
        assert A > 0 and W > 0
        excess = k-G
        exact_zero(excess-direct_midpoint_excess)
        assert 0 < excess < sp.Rational(2, t)*c2mid
        assert H-G > 0
        assert abs(h-q) <= H-G
        assert 2*(H-G) < excess
        exact_zero(excess-2*(H-G)
                   -sum(row["w"]*(row["coth"]-1)**2*row["norm"] for row in rows))
        numerator_reference = G*H-h*q
        assert 0 < numerator_reference-A < G*excess
        actual_numerator = G*tau2+h*tau1
        actual_determinant = c1*tau2-c2*tau1

        full_gram = sp.zeros(2, 2)
        joint_residual_gram = sp.zeros(3, 3)
        residual_norm = numerator_error = determinant_error = zero_current_residual = sp.Integer(0)
        numerator_columns = []
        for row in rows:
            current = row["current"]
            numerator_coefficient = G*row["coth"]*gamma0*current-h*current
            determinant_coefficient = c2*current+c1*row["coth"]*gamma0*current
            residual = row["electric"]-row["magnetic"]-gamma0*current
            coefficients = [numerator_coefficient, determinant_coefficient]
            for i in range(2):
                for j in range(2):
                    full_gram[i, j] += row["w"]*real_pair(coefficients[i], coefficients[j])
            complete_columns = coefficients+[residual]
            for i in range(3):
                for j in range(3):
                    joint_residual_gram[i, j] += row["w"]*real_pair(complete_columns[i], complete_columns[j])
            residual_norm += row["w"]*real_pair(residual, residual)
            numerator_error += row["w"]*real_pair(numerator_coefficient, residual)
            determinant_error += row["w"]*real_pair(determinant_coefficient, residual)/2
            numerator_columns.append(numerator_coefficient)
            if row["norm"] == 0:
                zero_current_residual += row["w"]*real_pair(residual, residual)
        expected_gram = sp.Matrix([[G*(G*k-h**2), c1*(G*k-h**2)],
                                   [c1*(G*k-h**2), c2**2*G+2*c1*c2*h+c1**2*k]])
        exact_matrix_zero(full_gram-expected_gram)
        baseline = sp.Matrix([[G*A, c1*A],
                              [c1*A, G*(c2**2+c1**2)+2*c1*c2*h]])
        rank_one = sp.Matrix([[G**2, G*c1], [G*c1, c1**2]])
        exact_matrix_zero(full_gram-baseline-excess*rank_one)
        exact_zero(baseline.det()-A*W**2)
        exact_matrix_zero(G*baseline/A-rank_one-sp.diag(0, W**2/A))
        assert baseline[0, 0] > 0 and baseline.det() > 0
        factor = 1+G*excess/A
        positive_semidefinite_two_by_two(full_gram-baseline)
        positive_semidefinite_two_by_two(factor*baseline-full_gram)
        exact_matrix_zero(factor*baseline-full_gram-excess*sp.diag(0, W**2/A))
        exact_zero((factor*baseline-full_gram)[0, 0])
        assert ((factor-G*excess/(2*A))*baseline-full_gram)[0, 0] < 0
        explicit_midpoint_factor = 1+2*G*c2mid/(t*A)
        assert 1 < factor < explicit_midpoint_factor
        positive_semidefinite_two_by_two(explicit_midpoint_factor*baseline-full_gram)
        assert zero_current_residual > 0
        assert residual_norm > zero_current_residual
        assert joint_residual_gram.det() >= 0
        assert numerator_error**2 <= full_gram[0, 0]*residual_norm
        assert 4*determinant_error**2 <= full_gram[1, 1]*residual_norm
        exact_zero(2*actual_numerator-numerator_reference-numerator_error)

        conservative_threshold = A**2/full_gram[0, 0]
        complete_threshold = numerator_reference**2/full_gram[0, 0]
        exact_zero(conservative_threshold/(A/G)-1/factor)
        assert A/G/explicit_midpoint_factor < conservative_threshold < A/G
        assert A/G/factor < complete_threshold < A/G*factor
        assert abs(complete_threshold/(A/G)-1) < factor-1

        # Saturate the exact full-reference threshold using complete
        # algebraic residual columns; then enlarge them. This tests
        # sharp Cauchy--Schwarz geometry only, not the physical source.
        saturated_norm = saturated_error = saturated_tau1 = saturated_tau2 = sp.Integer(0)
        enlarged_tau1 = enlarged_tau2 = sp.Integer(0)
        for row, coefficient in zip(rows, numerator_columns):
            saturated = -numerator_reference*coefficient/full_gram[0, 0]
            saturated_norm += row["w"]*real_pair(saturated, saturated)
            saturated_error += row["w"]*real_pair(coefficient, saturated)
            saturated_electric = (row["current"]+gamma0*row["current"]+saturated)/2
            enlarged_electric = (row["current"]+gamma0*row["current"]+2*saturated)/2
            saturated_tau1 -= row["w"]*real_pair(row["current"], saturated_electric)
            saturated_tau2 += row["w"]*row["coth"]*real_pair(row["current"], gamma0*saturated_electric)
            enlarged_tau1 -= row["w"]*real_pair(row["current"], enlarged_electric)
            enlarged_tau2 += row["w"]*row["coth"]*real_pair(row["current"], gamma0*enlarged_electric)
        exact_zero(saturated_norm-complete_threshold)
        exact_zero(saturated_error+numerator_reference)
        exact_zero(saturated_error**2-full_gram[0, 0]*saturated_norm)
        exact_zero(G*saturated_tau2+h*saturated_tau1)
        assert G*enlarged_tau2+h*enlarged_tau1 < 0

        orientations = []
        for sign in (-1, 1):
            direct_reference = direct_error = sp.Integer(0)
            for row in rows:
                current = row["current"]
                coefficient = c2*current+c1*row["coth"]*gamma0*current
                oriented_residual = row["electric"]-row["magnetic"]-sign*gamma0*current
                direct_reference += row["w"]*real_pair(
                    coefficient, (sp.eye(4)+sign*gamma0)*current)/2
                direct_error += row["w"]*real_pair(coefficient, oriented_residual)/2
            expected_reference = (W+sign*c2*q+sign*c1*H)/2
            reference_baseline = (c2+sign*c1)*(G+sign*h)/2
            exact_zero(direct_reference-expected_reference)
            exact_zero(direct_reference-reference_baseline
                       -sign*(c2*(q-h)+c1*(H-G))/2)
            exact_zero(actual_determinant-direct_reference-direct_error)
            assert direct_reference > 0 and reference_baseline > 0
            assert abs(direct_reference-reference_baseline) < c2*excess/2
            assert c2*excess/2 < c2*c2mid/t

            # Independently expand the inherited two-history expression.
            # It is used here to audit independent momenta and the full
            # references, rather than counted as an additional group.
            first = second = diagonal_only = sp.Integer(0)
            for i, left in enumerate(rows):
                for j, right in enumerate(rows):
                    first_term = (left["forward"]*right["forward"]
                                  -left["reverse"]*right["reverse"])
                    first_term *= right["sinh_gap"]
                    first_term *= (left["norm"]-sign*left["gamma"])
                    first_term *= (right["norm"]+sign*right["gamma"])/2
                    second_term = (right["sinh_gap"]-left["sinh_gap"])
                    second_term *= (right["forward"]*left["reverse"]
                                    -right["reverse"]*left["forward"])
                    second_term *= (left["norm"]+sign*left["gamma"])
                    second_term *= (right["norm"]+sign*right["gamma"])/4
                    assert first_term >= 0 and second_term >= 0
                    first += first_term
                    second += second_term
                    if i == j:
                        diagonal_only += first_term+second_term
            zero_gap_reference = c2zero*(G+sign*q)/2
            exact_zero(direct_reference-first-second-zero_gap_reference)
            assert first > 0 and second > 0 and zero_gap_reference > 0
            assert diagonal_only+zero_gap_reference < direct_reference
            assert first+second < direct_reference
            orientations.append({
                "sign": sign,
                "complete_reference_contraction_and_deviation_identity": True,
                "relative_reference_error_bounded_by_midpoint": True,
                "complete_independent_history_product_verified": True,
            })

        assert wrong_c1*wrong_tau2-wrong_c2*wrong_tau1 != actual_determinant
        assert full_gram[1, 1] != c2**2*G+c1**2*k
        exact_zero((c1*tau2-(c2-c2zero)*tau1)-actual_determinant-c2zero*tau1)
        assert c2zero*tau1 != 0
        signature = json.dumps({
            "midpoint_excess": str(excess),
            "relative_factor": str(factor),
            "conservative_threshold": str(conservative_threshold),
            "full_reference_threshold": str(complete_threshold),
            "full_gram": [str(value) for value in full_gram],
        }, sort_keys=True, separators=(",", ":"))
        output.append({
            "N": N,
            "t": t,
            "ordinary_midpoint": midpoint,
            "full_four_spinor_rows": len(rows),
            "common_momenta": sorted({row["p"] for row in rows}),
            "ordered_equal_gap_rows": len(equal_rows),
            "independent_transition_pairs": len(rows)**2,
            "exact_midpoint_excess_and_reflected_time_identity": True,
            "complete_gram_rank_one_identity_and_optimal_enclosure": True,
            "both_exact_residual_threshold_factors": True,
            "full_reference_threshold_saturated_numerator": "0",
            "enlarged_auxiliary_residual_has_negative_numerator": True,
            "current_zero_electric_row_retained": True,
            "negative_controls_reverse_arc_equal_gap_history_and_cross_term": True,
            "orientations": orientations,
            "exact_rational_result_sha256": hashlib.sha256(signature.encode()).hexdigest(),
        })
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    result = {
        "status": "passed",
        "primary_exact_check_groups": 2,
        "scientific_input_commit": "a0d2b249f0bc2a78b6a6118509a11c04936bf430",
        "external_positive_endpoint_commit": "375d6163f41b28920b69e719b300b5aaa38eb3a5",
        "scope": "exact finite full-spinor algebra; asymptotic physical rates are proved in the manuscript from the pinned inputs",
        "physical_haar_integral_evaluated": False,
        "physical_transfer_spectrum_constructed": False,
        "physical_source_alignment_established": False,
        "physical_endpoint_sign_established": False,
        "new_completion_credit": 0,
        "groups": {
            "symbolic_relative_gram_and_thresholds": exact_symbolic_relative_gram_and_thresholds(),
            "complete_four_spinor_midpoint_fixtures": exact_complete_spinor_midpoint_fixtures(),
        },
    }
    receipt = {
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "result": result,
    }
    output = json.dumps(receipt, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        args.write_receipt.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
