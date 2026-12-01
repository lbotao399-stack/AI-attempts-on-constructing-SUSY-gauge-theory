#!/usr/bin/env python3
"""Exact algebra for the complete determinant kernel and source remainder.

The finite complex four-spinor arrays are auxiliary identity fixtures.
They do not evaluate Haar integrals, original Pfaffians, or physical
transfer eigenvalues. No spinor output or thermal orientation is removed.
"""
import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


def zero(value):
    assert sp.cancel(sp.expand(value)) == 0


def real_pair(left, right):
    return sp.expand(sp.re((left.conjugate().T * right)[0]))


def independent_polynomial_identity():
    # x and y stand for exp(t E/2) in this algebra check only.
    x, y = sp.symbols("x y", positive=True)
    a0, a1, b0, b1 = sp.symbols("a0 a1 b0 b1", real=True)
    d0, d1, s0, s1, c20 = sp.symbols("d0 d1 s0 s1 c20", real=True)
    rows = [(d0, s0, (x-x**-1)/2, (x+x**-1)/2, a0, b0),
            (d1, s1, (y-y**-1)/2, (y+y**-1)/2, a1, b1)]
    c2 = c20 + sum(d*ch*a for d, s, sh, ch, a, b in rows)
    c1 = -sum(d*sh*b for d, s, sh, ch, a, b in rows)
    G = sum(d*s*sh*a for d, s, sh, ch, a, b in rows)
    q = sum(d*s*sh*b for d, s, sh, ch, a, b in rows)
    H = sum(d*s*ch*a for d, s, sh, ch, a, b in rows)
    h = sum(d*s*ch*b for d, s, sh, ch, a, b in rows)
    for sign in (-1, 1):
        direct = (c2*(G+sign*q)+c1*(h+sign*H))/2
        first = second = 0
        for di, si, shi, chi, ai, bi in rows:
            for dj, sj, shj, chj, aj, bj in rows:
                first += di*dj*sj*(ai-sign*bi)*(aj+sign*bj)*(shi*chj+chi*shj)/4
                second += di*dj*(sj-si)*(ai+sign*bi)*(aj+sign*bj)*(shj*chi-chj*shi)/8
        zero_gap = c20*(G+sign*q)/2
        zero(direct-first-second-zero_gap)
        # Omitting the ordered zero-gap current loses this exact term.
        zero(direct-direct.subs(c20, 0)-zero_gap)

    # Independently expand the two complete coefficient-column Gram entries.
    G, h, k, c1, c2 = sp.symbols("G h k c1 c2", real=True)
    pnorm = G*(G*k-h**2)
    dnorm = c2**2*G+2*c1*c2*h+c1**2*k
    mixed = G*c1*k-h*c2*G+(G*c2-h*c1)*h
    zero(mixed-c1*(G*k-h**2))
    zero(pnorm*dnorm-mixed**2-(G*k-h**2)*(G*c2+c1*h)**2)
    return {
        "both_orientation_determinant_identities": True,
        "independent_history_symmetrization_factors_one_fourth_one_eighth": True,
        "complete_equal_gap_current_term": True,
        "exact_signed_cross_coefficient_and_joint_gram_determinant": True,
    }


def full_four_spinor_fixtures():
    I = sp.I
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    assert gamma0 == gamma0.conjugate().T
    assert gamma0*gamma0 == sp.eye(4)
    # Each listed transition retains all four complex output positions.
    # Momentum labels remain attached to whole transitions. Every pair of
    # histories is included, including distinct common momenta.
    source_rows = [
        (0, sp.Rational(7, 5), sp.Rational(1),
         sp.Matrix([1, I, 2, -1]), sp.Matrix([I, 2, -1, 1+I])),
        (1, sp.Rational(5, 4), sp.Rational(3, 4),
         sp.Matrix([1+I, 2, 3*I, 1]), sp.Matrix([2, 1-I, I, -2])),
        (-1, sp.Rational(9, 8), sp.Rational(1),
         sp.Matrix([2, -I, 1+I, 3]), sp.Matrix([1, 2*I, -3, 1])),
        (0, sp.Rational(4, 3), sp.Rational(5, 6),
         sp.zeros(4, 1), sp.Matrix([3, I, -2, 1+I])),
    ]
    equal_rows = [(0, sp.Rational(1), sp.Matrix([1, 2*I, -1, I])),
                  (1, sp.Rational(5, 6), sp.Matrix([I, 1, 2, 1-I]))]
    output = []
    for N in (36, 39):
        t = N//3
        # A positive scalar fixture for Z; its symbolic role and N^3 remain.
        partition = sp.Rational(13, 7)
        normalization = N**3*partition
        c2zero = sum(r**(N-4)*real_pair(current, current)/normalization
                     for p, r, current in equal_rows)
        c2 = c2zero
        c1 = G = q = H = h = k = tau1 = tau2 = 0
        wrong_c2 = c2zero
        wrong_c1 = wrong_tau1 = wrong_tau2 = 0
        rows = []
        for p, r, s, current, electric in source_rows:
            magnetic = current-electric
            forward = r**(N-t-2)*s**(t-2)/normalization
            reverse = s**(N-t-2)*r**(t-2)/normalization
            sinh_gap = (r/s-s/r)/2
            ordinary = forward+reverse
            derivative = (forward-reverse)*sinh_gap
            gamma_weight = ordinary*sinh_gap
            coth = gamma_weight/derivative
            a = real_pair(current, current)
            b = real_pair(current, gamma0*current)
            assert a >= abs(b)
            assert forward > reverse > 0
            assert derivative > 0
            assert coth > 1
            c2 += ordinary*a
            c1 -= (forward-reverse)*b
            G += derivative*a
            q += derivative*b
            H += gamma_weight*a
            h += gamma_weight*b
            k += derivative*coth**2*a
            tau1 -= derivative*real_pair(current, electric)
            tau2 += gamma_weight*real_pair(current, gamma0*electric)
            wrong_c2 += forward*a
            wrong_c1 -= forward*b
            wrong_tau1 -= forward*sinh_gap*real_pair(current, electric)
            wrong_tau2 += forward*sinh_gap*real_pair(current, gamma0*electric)
            rows.append({"p": p, "f": forward, "r": reverse,
                         "s": sinh_gap, "a": a, "b": b,
                         "w": derivative, "coth": coth,
                         "current": current, "electric": electric,
                         "magnetic": magnetic})
        delta = c1*tau2-c2*tau1
        numerator = h*tau1+G*tau2
        W = c1*h+c2*G
        assert c2 > c2zero > 0
        assert G > abs(h)
        assert W > 0
        assert k-G > 0
        assert k < G+2*c2/t
        assert wrong_c1*wrong_tau2-wrong_c2*wrong_tau1 != delta
        assert gamma0*rows[0]["current"] != rows[0]["current"]
        assert gamma0*rows[0]["current"] != -rows[0]["current"]

        orientations = []
        for sign in (-1, 1):
            first = second = diagonal_only = 0
            for i, left in enumerate(rows):
                for j, right in enumerate(rows):
                    # These exact rational arc products equal the full
                    # hyperbolic sum/difference kernels also when t is odd.
                    first_term = (left["f"]*right["f"]-left["r"]*right["r"])
                    first_term *= right["s"]*(left["a"]-sign*left["b"])
                    first_term *= (right["a"]+sign*right["b"])/2
                    second_term = (right["s"]-left["s"])
                    second_term *= (right["f"]*left["r"]-right["r"]*left["f"])
                    second_term *= (left["a"]+sign*left["b"])
                    second_term *= (right["a"]+sign*right["b"])/4
                    assert first_term >= 0
                    assert second_term >= 0
                    first += first_term
                    second += second_term
                    if i == j:
                        diagonal_only += first_term+second_term
            zero_gap = c2zero*(G+sign*q)/2
            reference = (c2*(G+sign*q)+c1*(h+sign*H))/2
            zero(reference-first-second-zero_gap)
            assert first > 0
            assert second > 0
            assert zero_gap > 0
            assert diagonal_only+zero_gap < reference

            residual_norm = scalar_error = direct_reference = 0
            coeff_norm = numerator_norm = mixed_coeff = 0
            numerator_error = current_zero_residual = 0
            gram = sp.zeros(3, 3)
            for row in rows:
                current = row["current"]
                residual = row["electric"]-row["magnetic"]-sign*gamma0*current
                coefficient = c2*current+c1*row["coth"]*gamma0*current
                numerator_coefficient = G*row["coth"]*gamma0*current-h*current
                residual_norm += row["w"]*real_pair(residual, residual)
                scalar_error += row["w"]*real_pair(coefficient, residual)/2
                direct_reference += row["w"]*real_pair(
                    coefficient, (sp.eye(4)+sign*gamma0)*current)/2
                coeff_norm += row["w"]*real_pair(coefficient, coefficient)
                numerator_norm += row["w"]*real_pair(numerator_coefficient,
                                                     numerator_coefficient)
                mixed_coeff += row["w"]*real_pair(numerator_coefficient,
                                                  coefficient)
                numerator_error += row["w"]*real_pair(numerator_coefficient,
                                                      residual)
                columns = [numerator_coefficient, coefficient, residual]
                for i in range(3):
                    for j in range(3):
                        gram[i, j] += row["w"]*real_pair(columns[i], columns[j])
                if current == sp.zeros(4, 1):
                    current_zero_residual += row["w"]*real_pair(residual, residual)
            zero(direct_reference-reference)
            zero(delta-reference-scalar_error)
            zero(2*numerator-sign*(G*H-h*q)-numerator_error)
            zero(coeff_norm-(c2**2*G+2*c1*c2*h+c1**2*k))
            zero(numerator_norm-G*(G*k-h**2))
            zero(mixed_coeff-c1*(G*k-h**2))
            zero(numerator_norm*coeff_norm-mixed_coeff**2-W**2*(G*k-h**2))
            assert coeff_norm < c2**2*G+2*c1*c2*h+c1**2*(G+2*c2/t)
            assert coeff_norm != c2**2*G+c1**2*k
            assert 4*scalar_error**2 <= coeff_norm*residual_norm
            assert numerator_error**2 <= numerator_norm*residual_norm
            assert gram.det() >= 0
            assert current_zero_residual > 0
            assert residual_norm-current_zero_residual < residual_norm
            orientations.append({"sign": sign,
                                 "positive_three_complete_kernel_terms": True,
                                 "exact_actual_determinant_and_shared_remainder": True,
                                 "complete_error_coefficient_and_thermal_bound": True,
                                 "shared_two_column_gram_determinant": True})
        output.append({"N": N, "t": t, "full_spinor_rows": len(rows),
                       "common_momenta": sorted(set(row[0] for row in source_rows)),
                       "ordered_equal_gap_rows": len(equal_rows),
                       "current_zero_electric_row_retained_in_residual_norm": True,
                       "negative_controls_reverse_arc_diagonal_history_and_cross_term": True,
                       "orientations": orientations})
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    result = {
        "status": "passed",
        "primary_exact_check_groups": 2,
        "scope": "finite exact full-spinor algebra; no physical Haar integral or source-relative margin",
        "groups": {
            "independent_two_history_polynomial_identity": independent_polynomial_identity(),
            "complete_four_spinor_determinants_and_remainders": full_four_spinor_fixtures(),
        },
    }
    receipt = {"verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "result": result}
    output = json.dumps(receipt, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        args.write_receipt.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
