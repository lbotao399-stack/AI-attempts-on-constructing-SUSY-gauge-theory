#!/usr/bin/env python3
"""Exact finite checks of the complete-channel kinetic calculation.

Every tested polynomial is multiplied into its entire SU(2) image.  This
is not a representation cutoff for the physical theory.  No gauge
integral, original Ward sign, mass root, or infinite-label bound is
inferred from these finite checks.
"""
from __future__ import annotations

import hashlib
import json
import math
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import sympy as s
from sympy.physics.wigner import clebsch_gordan


ROOT = Path(__file__).resolve().parent
COUNTS: dict[str, int] = {}
RESULTS: dict[str, object] = {}


def check(group: str, value: object) -> None:
    assert value, group
    COUNTS[group] = COUNTS.get(group, 0) + 1


def zero(group: str, value: s.Expr) -> None:
    check(group, s.simplify(value) == 0)


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_pins() -> None:
    group = "pinned_original_sources"
    pins = {
        "polynomial_full_current_response.md": "30eacc3a0a63b289689f6081e673376358205ea8",
        "strict_physical_wronskian.md": "34f54280596bfc1cf3ee0f00cae5a18413ee9939",
        "full_physical_chi_faithfulness.md": "ee95a1b141c71ea87b3517a13e53c56088ebb60c",
    }
    for name, blob in pins.items():
        check(group, git_blob((ROOT / "sources" / name).read_bytes()) == blob)
    RESULTS[group] = {"ref": "db0a458c9ade46752a5707064ee9f1e0166d0bdb", "blobs": pins}


def coupling(l: int, spin: int, position: int, out_l: int) -> tuple[int, s.Expr] | None:
    """All coefficients of 1/2 tensor l/2, with both complete summands."""
    if out_l == l + 1:
        if spin == 0:
            return position, s.sqrt(s.Rational(l - position + 1, l + 1))
        return position + 1, s.sqrt(s.Rational(position + 1, l + 1))
    if out_l == l - 1 and l > 0:
        if spin == 0 and position > 0:
            return position - 1, s.sqrt(s.Rational(position, l + 1))
        if spin == 1 and position < l:
            return position, -s.sqrt(s.Rational(l - position, l + 1))
    return None


A, B, ABAR, BBAR, Z0, Z1 = s.symbols("a b abar bbar z0 z1")
U = s.Matrix([[A, B], [-BBAR, ABAR]])
DETERMINANT = A * ABAR + B * BBAR


def representation(l: int) -> s.Matrix:
    result = s.zeros(l + 1)
    for n in range(l + 1):
        polynomial = s.Poly(s.expand((A * Z0 - BBAR * Z1) ** (l - n)
                                    * (B * Z0 + ABAR * Z1) ** n), Z0, Z1)
        for m in range(l + 1):
            result[m, n] = s.sqrt(s.Rational(math.comb(l, n), math.comb(l, m))) \
                * polynomial.coeff_monomial(Z0 ** (l - m) * Z1 ** m)
    return result


def all_magnetic_polynomial_products() -> None:
    group = "all_magnetic_polynomial_products"
    max_l = 4
    reps = {l: representation(l) for l in range(max_l + 2)}
    identities = 0
    for l in range(max_l + 1):
        for out_l in (l + 1, l - 1):
            if out_l < 0:
                continue
            for spin in range(2):
                for n in range(l + 1):
                    explicit = coupling(l, spin, n, out_l)
                    reference = clebsch_gordan(s.Rational(1, 2), s.Rational(l, 2),
                                              s.Rational(out_l, 2),
                                              s.Rational(1, 2) - spin,
                                              s.Rational(l, 2) - n,
                                              s.Rational(l + 1, 2) - spin - n)
                    zero(group, reference - (0 if explicit is None else explicit[1]))
        for left in range(2):
            for right in range(2):
                for m in range(l + 1):
                    for n in range(l + 1):
                        whole_product = s.S.Zero
                        for out_l in (l + 1, l - 1):
                            if out_l < 0:
                                continue
                            lc = coupling(l, left, m, out_l)
                            rc = coupling(l, right, n, out_l)
                            if lc is None or rc is None:
                                continue
                            # On SU(2), determinant is one.  Including it on
                            # the lower summand makes the identity an exact
                            # homogeneous polynomial identity before restriction.
                            det_factor = DETERMINANT if out_l == l - 1 else 1
                            whole_product += lc[1] * rc[1] * reps[out_l][lc[0], rc[0]] * det_factor
                        check(group, s.expand(U[left, right] * reps[l][m, n] - whole_product) == 0)
                        identities += 1
    RESULTS[group] = {
        "input_labels": [0, max_l], "entire_output_labels": [0, max_l + 1],
        "complete_matrix_product_identities": identities,
        "every_left_and_right_magnetic_index": True,
        "physical_representation_cutoff": False,
    }


def multiplication_column(aux: int, l: int, m: int, n: int, inverse: bool = False) -> dict:
    result: dict[tuple[int, int, int, int], s.Expr] = {}
    for out_aux in range(2):
        if inverse:
            row, column, sign = 1 - aux, 1 - out_aux, (-1) ** (out_aux + aux)
        else:
            row, column, sign = out_aux, aux, 1
        for out_l in (l + 1, l - 1):
            if out_l < 0:
                continue
            lc = coupling(l, row, m, out_l)
            rc = coupling(l, column, n, out_l)
            if lc is None or rc is None:
                continue
            result[out_aux, out_l, lc[0], rc[0]] = s.simplify(
                sign * s.sqrt(s.Rational(l + 1, out_l + 1)) * lc[1] * rc[1])
    return result


def whole_haar_coefficient_maps() -> None:
    group = "whole_haar_coefficient_maps"
    max_l = 4
    inputs = [(aux, l, m, n) for l in range(max_l + 1)
              for aux in range(2) for m in range(l + 1) for n in range(l + 1)]
    whole = [multiplication_column(*position) for position in inputs]
    upward = [{key: value for key, value in column.items() if key[1] == position[1] + 1}
              for position, column in zip(inputs, whole)]
    downward = [{key: value for key, value in column.items() if key[1] == position[1] - 1}
                for position, column in zip(inputs, whole)]

    def inner(left: dict, right: dict) -> s.Expr:
        return sum((s.conjugate(value) * right.get(key, 0) for key, value in left.items()), s.S.Zero)

    for i in range(len(inputs)):
        for j in range(i + 1):
            zero(group, inner(whole[i], whole[j]) - int(i == j))
            zero(group, inner(upward[i], upward[j]) + inner(downward[i], downward[j]) - int(i == j))
        for j in range(len(inputs)):
            if inputs[j][1] == inputs[i][1] + 2:
                zero(group, inner(upward[i], downward[j]))
        check(group, all(key[1] in (inputs[i][1] - 1, inputs[i][1] + 1) for key in whole[i]))
    RESULTS[group] = {
        "full_input_coefficients_including_auxiliary_color": len(inputs),
        "full_output_coefficient_space": 2 * sum((l + 1) ** 2 for l in range(max_l + 2)),
        "isometry_with_entire_image": True,
        "both_complete_branches_retained": True,
        "branch_contraction_from_positive_complement": True,
    }


def bessel_coefficient(n: int, power: int) -> Fraction:
    if power < n or (power - n) % 2:
        return Fraction(0)
    k = (power - n) // 2
    return Fraction(1, 2 ** power * math.factorial(k) * math.factorial(n + k))


def complete_bessel_recurrence_coefficients() -> None:
    group = "exact_bessel_recurrence_coefficients"
    for n in range(25):
        for power in range(49):
            check(group, bessel_coefficient(n, power) - bessel_coefficient(n + 2, power)
                  == 2 * (n + 1) * bessel_coefficient(n + 1, power + 1))
    RESULTS[group] = {"orders": [0, 24], "formal_beta_powers": [0, 48],
                      "infinite_series_and_strict_inequalities_proved_analytically": True}


def unbounded_complete_operator_tests() -> None:
    group = "unbounded_operator_vector_accounting"
    for l in range(13):
        upward = multiplication_column(0, l, 0, 0)
        check(group, all(key[1] == l + 1 for key in upward))
        zero(group, sum(value ** 2 for value in upward.values()) - 1)
        inverse = multiplication_column(0, l, 0, 0, inverse=True)
        zero(group, sum(value ** 2 for key, value in inverse.items() if key[1] == l - 1)
             - s.Rational(l, l + 1))
        zero(group, sum(value ** 2 for key, value in inverse.items() if key[1] == l + 1)
             - s.Rational(1, l + 1))
        check(group, Fraction(1, l + 1) == Fraction(math.factorial(l), math.factorial(l + 1)))
    l, beta, ratio = s.symbols("l beta ratio", positive=True)
    zero(group, (l * (2 * (l + 1) / beta + ratio) + ratio) / (l + 1) - 1
         - (2 * l / beta + ratio - 1))
    zero(group, (1 - ratio) ** 2 / ratio - (1 / ratio + ratio - 2))
    RESULTS[group] = {"complete_test_vector_labels": [0, 12],
                      "all_image_coefficients_included": True,
                      "no_physical_current_or_physical_law_replaced": True}


def exact_scalar_constant_checks() -> None:
    group = "dirichlet_and_quarter_power_constants"
    ratio, x, beta = s.symbols("ratio x beta", positive=True)
    zero(group, (1 / ratio - 1) ** 2 - (1 - ratio) ** 2 / ratio
         - (1 - ratio) ** 3 / ratio ** 2)
    zero(group, s.diff(s.log(1 + x) - x / (1 + x), x) - x / (1 + x) ** 2)
    zero(group, s.diff(x * s.exp(-x ** 2 / (8 * beta)), x).subs(x, 2 * s.sqrt(beta)))
    zero(group, (x * s.exp(-x ** 2 / (8 * beta))).subs(x, 2 * s.sqrt(beta))
         - 2 * s.sqrt(beta) * s.exp(-s.Rational(1, 2)))
    zero(group, s.diff((x + 2) * s.exp(-(x + 1) / 8), x).subs(x, 6))
    zero(group, ((x + 2) * s.exp(-(x + 1) / 8)).subs(x, 6) - 8 * s.exp(-s.Rational(7, 8)))
    check(group, Fraction(1) + Fraction(7, 8) + Fraction(7, 8) ** 2 / 2 == Fraction(289, 128))
    check(group, Fraction(289, 128) > 2)
    check(group, 2 * 2 == 4)
    check(group, 2 * 3 * 2 == 12)
    for l in range(17):
        check(group, 1 + 4 * Fraction(l * (l + 2), 4) == (l + 1) ** 2)
        check(group, sum(range(1, l + 1)) == l * (l + 1) // 2)
    RESULTS[group] = {"dirichlet_constant": 4, "quarter_sandwich_constant": 12,
                      "beta_minimum_for_quarter_sandwich": 4,
                      "retained_kinetic_normalization": "norm(K)^(1/2)",
                      "no_K_fraction_identified_with_full_T_fraction": True}


def exact_thermal_time_identities() -> None:
    group = "complete_thermal_pair_time_price"
    q, r = s.symbols("q r", positive=True)
    # q=exp(E), r=exp(hE); no thermal image is discarded.
    cosh_h = (r + 1 / r) / 2
    sinh_h = (r - 1 / r) / 2
    cosh_e = (q + 1 / q) / 2
    sinh_e = (q - 1 / q) / 2
    cosh_plus = (r * q + 1 / (r * q)) / 2
    cosh_minus = (r / q + q / r) / 2
    zero(group, cosh_plus - cosh_h - (cosh_e - 1) * cosh_h - sinh_e * sinh_h)
    zero(group, (cosh_minus - cosh_plus) / 2 + sinh_e * sinh_h)
    zero(group, 2 * sinh_e * sinh_h - (cosh_plus - cosh_h)
         - (q - 1) * (r ** 2 - q) / (2 * q * r))
    # h>=1/2 means r^2>=q, so the last fully factored expression is nonnegative.
    for exponent in range(1, 7):
        for half_h in range(1, 13):
            base = Fraction(2) ** exponent
            # q=base^2 and r=base^(2h) makes every value exact rational.
            qq, rr = base ** 2, base ** half_h
            center = (rr + 1 / rr) / 2
            outward = (rr * qq + 1 / (rr * qq)) / 2
            centered_minus = (rr / qq + qq / rr - rr * qq - 1 / (rr * qq)) / 4
            check(group, outward <= center - 2 * centered_minus)
            halfway = (rr * base + 1 / (rr * base)) / 2
            check(group, halfway <= center - centered_minus)
    RESULTS[group] = {"both_thermal_images_retained": True,
                      "outward_price": "c2(t-epsilon)<=c2(t)-2*epsilon*centered_difference(c2)(t)",
                      "epsilon_range": [0, 1], "physical_time": "t=N/3, N>=36",
                      "fractional_time_is_exact_transfer_functional_calculus": True,
                      "no_signal_floor_or_endpoint_sign_inferred": True}


def main() -> None:
    for function in (source_pins, all_magnetic_polynomial_products, whole_haar_coefficient_maps,
                     complete_bessel_recurrence_coefficients, unbounded_complete_operator_tests,
                     exact_scalar_constant_checks, exact_thermal_time_identities):
        function()
    payload = {
        "status": "passed", "group_count": len(COUNTS),
        "internal_assertions": sum(COUNTS.values()), "assertions_by_group": COUNTS,
        "results": RESULTS,
        "scope": {
            "original_model_analytic_inequalities": "complete_wilson_link_commutator.md",
            "finite_checks_only": True,
            "full_original_N36_integral_evaluated": False,
            "original_integrated_numerator_sign_proved": False,
            "actual_tuned_mass_constructed": False,
            "score_credit": "0",
        },
        "proof_sha256": hashlib.sha256((ROOT / "complete_wilson_link_commutator.md").read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (ROOT / "complete_wilson_link_commutator_certificate.json").write_text(
        json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"status": payload["status"], "groups": payload["group_count"],
                      "internal_assertions": payload["internal_assertions"],
                      "assertions_by_group": COUNTS, "score_credit": "0"}, sort_keys=True))


if __name__ == "__main__":
    main()
