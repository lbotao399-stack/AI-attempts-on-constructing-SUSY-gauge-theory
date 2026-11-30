#!/usr/bin/env python3
"""Read-only distinct review of the original conditional pulse comparison.

No author code is imported.  The temporal replay instead inverts the
complete antiperiodic scalar Wilson denominator in Q[z]/(z**N+1).
These are review checks, adding zero primary scientific method groups.
"""
from __future__ import annotations

from fractions import Fraction as F
from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = HERE.parents[5]


def quadratic_operations(cosh):
    """Exact arithmetic modulo r**2-2*cosh*r+1; both roots retained."""
    def add(first, second):
        return first[0] + second[0], first[1] + second[1]

    def mul(first, second):
        return (first[0] * second[0] - first[1] * second[1],
                first[0] * second[1] + first[1] * second[0]
                + 2 * cosh * first[1] * second[1])

    def inv(value):
        norm = value[0]**2 + 2 * cosh * value[0] * value[1] + value[1]**2
        assert norm
        return (value[0] + 2 * cosh * value[1]) / norm, -value[1] / norm

    def power(value, exponent):
        result = (F(1), F())
        while exponent:
            if exponent & 1:
                result = mul(result, value)
            value = mul(value, value)
            exponent >>= 1
        return result

    return add, mul, inv, power


def independent_temporal_inverse():
    z = sp.Symbol("z")
    cases = []
    for period in (42, 45):
        time = period // 3 + 1
        for mass in (F(-1, 2592), F(), F(1, 2592)):
            traces = []
            for spatial_momentum in ("zero", "three_two_pi_over_three"):
                coefficient = F(1) + mass if spatial_momentum == "zero" else F(11, 2) + mass
                spatial_square = F() if spatial_momentum == "zero" else F(9, 4)
                scalar = coefficient**2 + 1 + spatial_square
                modulus = sp.Poly(z**period + 1, z, domain=sp.QQ)
                # z^-1=-z^(N-1) is the actual antiperiodic continuation.
                denominator = sp.Poly(scalar - coefficient * z
                                      + coefficient * z**(period - 1), z, domain=sp.QQ)
                inverse = sp.invert(denominator, modulus)
                assert (denominator * inverse).rem(modulus).as_expr() == 1
                gamma_numerator = sp.Poly(-2 * (z + z**(period - 1)), z, domain=sp.QQ)
                scalar_numerator = sp.Poly(4 * coefficient - 2 * z
                                           + 2 * z**(period - 1), z, domain=sp.QQ)
                gamma_trace = -(gamma_numerator * inverse).rem(modulus).nth(period - time)
                scalar_trace = -(scalar_numerator * inverse).rem(modulus).nth(period - time)
                gamma_trace, scalar_trace = F(gamma_trace), F(scalar_trace)

                if spatial_momentum == "zero":
                    target_gamma = 2 * (coefficient**(period - time - 1)
                                        + coefficient**(time - 1)) / (1 + coefficient**period)
                    target_scalar = 2 * (coefficient**(period - time - 1)
                                         - coefficient**(time - 1)) / (1 + coefficient**period)
                else:
                    cosh = scalar / (2 * coefficient)
                    add, mul, inv, power = quadratic_operations(cosh)
                    root = (F(), F(1))
                    first, second = power(root, time), power(root, period - time)
                    thermal_denominator = add((F(1), F()), power(root, period))
                    target_gamma = mul(mul((F(2) / coefficient, F()), add(first, second)),
                                       inv(thermal_denominator))
                    difference = add(first, (-second[0], -second[1]))
                    twice_sinh = add(inv(root), (F(), F(-1)))
                    target_scalar = mul(mul((4 * (coefficient - cosh) / coefficient, F()), difference),
                                        inv(mul(twice_sinh, thermal_denominator)))
                    assert target_gamma[1] == 0 and target_scalar[1] == 0
                    target_gamma, target_scalar = target_gamma[0], target_scalar[0]
                assert gamma_trace == target_gamma
                assert scalar_trace == target_scalar
                assert gamma_trace > 0
                if mass == 0 and spatial_momentum == "zero":
                    assert gamma_trace == 2 and scalar_trace == 0
                traces.append((gamma_trace, scalar_trace))
            assert traces[0][0] > traces[1][0] > 0
            cases.append({"N": period, "mass": str(mass),
                          "complete_antiperiodic_polynomial_inverse": True,
                          "both_thermal_trace_formulas": True,
                          "positive_trace_separation": True})
    return cases


def independent_algebra():
    unit, zero = sp.eye(2), sp.zeros(2)
    pauli = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
    gamma = [zero.row_join(unit).col_join(unit.row_join(zero))]
    gamma += [zero.row_join(sp.I * value).col_join((-sp.I * value).row_join(zero))
              for value in pauli]
    charge = gamma[0] * gamma[2]
    propagator = sp.Matrix(4, 4, sp.symbols("entry0:16"))
    probe = gamma[0] * gamma[1]
    assert probe.T * charge == -charge * probe
    assert sp.expand(sp.trace(charge * gamma[1] * propagator * charge.inv() * probe.T)
                     + sp.trace(gamma[0] * propagator)) == 0
    assert sp.expand(sp.trace(charge * gamma[0] * gamma[1] * propagator * charge.inv() * probe.T)
                     - sp.trace(propagator)) == 0

    ratio, trace_zero, trace_other = sp.symbols("ratio trace_zero trace_other", real=True)
    mean, cosine = (1 + 2 * ratio) / 3, (ratio - 1) / 3
    assert sp.expand(mean + cosine - ratio) == 0
    assert sp.expand(mean - cosine / 2 - (1 + ratio) / 2) == 0
    reflected_mean, reflected_cosine = (2 * ratio - 1) / 3, (ratio + 1) / 3
    assert sp.expand(reflected_mean + reflected_cosine - ratio) == 0
    assert sp.expand(reflected_mean - reflected_cosine / 2 - (ratio - 1) / 2) == 0
    original = ratio * ((1 + 2 * ratio) * trace_zero + (ratio - 1) * trace_other)
    positive_products = (trace_zero - trace_other) * ratio + (2 * trace_zero + trace_other) * ratio**2
    assert sp.expand(original - positive_products) == 0
    assert (F(5, 6) - F(1, 15)) * F(15, 16) == F(23, 32)
    assert (F(1, 4) - F(1, 8)) / 2 == F(1, 16)
    assert (F(1, 8) - F(1, 8) / 2) / 2 == F(1, 32)
    assert 6 * F(17, 16)**5 < 12
    assert F(257, 288) < 1
    assert 48 * 8 < 36**40 and 4096 < 36**6
    assert F(83, 3) > 27
    assert 27 * 36**3 - 276 > 1 and 36 > 8
    assert F(2) - F(1, 2592) > 1
    assert F(2) - F(1, 2) == F(3, 2)
    # Exact complete Chebyshev parity, including both possible cutoff parities.
    argument = sp.Symbol("argument")
    for label in (229, 234):
        # The coefficient formula provides a distinct calculation from
        # the author's forward character recurrence.
        pulse = F(256 * (36 if label == 229 else 39)**2 - 1,
                  256 * (36 if label == 229 else 39)**2 + 1)
        value = sum(((-1)**index * sp.binomial(label - index, index)
                     * (2 * sp.Rational(pulse))**(label - 2 * index)
                     for index in range(label // 2 + 1)), sp.Rational(0))
        negative = sum(((-1)**index * sp.binomial(label - index, index)
                        * (-2 * sp.Rational(pulse))**(label - 2 * index)
                        for index in range(label // 2 + 1)), sp.Rational(0))
        assert value / (label + 1) > sp.Rational(5, 6)
        assert negative == (-1)**label * value
    return {"complete_four_spinor_readouts_checked": 2,
            "original_and_reflected_spatial_masks_checked": True,
            "positive_product_rewrite_checked": True,
            "actual_omitted_labels_checked_by_binomial_formula": [229, 234],
            "signed_tail_fraction": "23/32", "both_star_mean_deficit_fraction": "1/16",
            "paired_error_fraction": "1/32",
            "original_pfaffian_path_gap_constants_checked": True,
            "independent_temporal_inverse_cases": independent_temporal_inverse(),
            "additional_primary_groups": 0}


def main():
    record = json.loads((HERE / "separator_review.json").read_text())
    assert record["input_commit"] == "836b6f54e8a21c5478d0f681924a3e88bb29420b"
    assert record["input_tree"] == "ed039a5f4a882427ef795901318e3c2a57ae36ca"
    assert record["reviewer"] == "ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension"
    assert record["author_reviewed"] == "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit"
    assert record["decision"] == "accept_conditional_obstruction_only"
    assert record["additional_primary_groups"] == 0 and record["new_completion_credit"] == 0
    assert len(record["bindings"]) == 18
    for row in record["bindings"]:
        path = (REPOSITORY / row["repository_path"]) if "repository_path" in row else (PACKET / row["path"])
        data = path.read_bytes()
        assert len(data) == row["bytes"] and sha256(data).hexdigest() == row["sha256"]
        assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == row["git_blob"]
    assert sha256((HERE / "separator_review.md").read_bytes()).hexdigest() == record["review_document_sha256"]
    assert sha256(Path(__file__).read_bytes()).hexdigest() == record["review_verifier_sha256"]
    assert independent_algebra() == record["independent_exact_checks"]
    author = json.loads((PACKET / "separator/complete_pulse_current_comparison_receipt.json").read_text())
    assert author["status"] == "passed" and author["primary_exact_method_groups"] == 2
    assert author["conditional_obstruction_excludes_an_integrated_actual_current_bound"] is False
    assert author["actual_interacting_current_or_haar_integral_evaluated"] is False
    print(json.dumps({"passed": True, "bound_author_files": 4,
                      "bound_source_copies": 7, "bound_original_source_blobs": 7,
                      "additional_primary_groups": 0,
                      "conditional_obstruction_accepted": True,
                      "integrated_actual_current_obstruction_certified": False,
                      "physical_origin_exclusion_certified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
