#!/usr/bin/env python3
"""Read-only independent signed-component bindings and scalar algebra.

No author verifier is imported. These review checks add no primary group.
"""
from hashlib import sha256
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent


def independent_checks():
    c1, c2, dc1, dc2, tau1, tau2 = sp.symbols("c1 c2 dc1 dc2 tau1 tau2")
    numerator = dc1 * tau1 - dc2 * tau2
    determinant = c1 * tau2 - c2 * tau1
    wronskian = c1 * dc1 - c2 * dc2
    assert sp.expand(wronskian * tau1 - c1 * numerator - dc2 * determinant) == 0
    assert sp.expand(wronskian * tau2 - c2 * numerator - dc1 * determinant) == 0
    electric, magnetic, current, slack = sp.symbols("electric magnetic current slack", positive=True)
    ratio = (magnetic - electric - current) / (-2 * current)
    assert sp.simplify(ratio - (1 + (electric - magnetic) / current) / 2) == 0
    assert sp.simplify(ratio.subs(magnetic, electric + current / 2 - slack)
                       - sp.Rational(1, 4) - slack / (2 * current)) == 0

    # These stand for exactly 2^-t, 3^-t, 5^-t. N=3t keeps both
    # orientations as the first and second powers of those numbers.
    a, b, c = sp.symbols("two_to_minus_t three_to_minus_t five_to_minus_t", positive=True)
    electric_coefficients = [
        sp.Rational(16, 9) * b / a * (1 + a**3) / (1 + b**3) * (b - c) / (a - c),
        -sp.Integer(1),
        sp.Rational(5, 9) * b / c * (1 + c**3) / (1 + b**3) * (a - b) / (a - c),
    ]
    frequencies = [a, b, c]
    differences = [sp.Rational(3, 2), sp.Rational(8, 3), sp.Rational(24, 5)]
    for power in (1, 2):
        assert sp.factor(sum(electric_coefficients[j] * differences[j]
                             * frequencies[j]**power / (1 + frequencies[j]**3)
                             for j in range(3))) == 0
    assert sp.Rational(32, 9) * sp.Rational(2, 3)**4 == sp.Rational(512, 729) < 1
    assert sp.Rational(25, 162) * sp.Rational(5, 3)**6 == sp.Rational(390625, 118098) > 3

    squared_coefficients = sp.symbols("square_one square_two square_three", nonnegative=True)
    scalar_one = 2 * sum(squared_coefficients[j] * (x**2 - x) / (1 + x**3)
                         for j, x in enumerate(frequencies))
    scalar_two = 2 * sum(squared_coefficients[j] * (x**2 + x) / (1 + x**3)
                         for j, x in enumerate(frequencies))
    derivative_one = sum(squared_coefficients[j] * differences[j] * (x**2 + x) / (1 + x**3)
                         for j, x in enumerate(frequencies))
    derivative_two = -sum(squared_coefficients[j] * differences[j] * (x - x**2) / (1 + x**3)
                          for j, x in enumerate(frequencies))
    full_pair_sum = 4 * sum(
        squared_coefficients[j] * squared_coefficients[k] * (differences[k] - differences[j])
        * (frequencies[j]**2 * frequencies[k] - frequencies[j] * frequencies[k]**2)
        / ((1 + frequencies[j]**3) * (1 + frequencies[k]**3))
        for j in range(3) for k in range(j + 1, 3))
    assert sp.factor(scalar_one * derivative_one - scalar_two * derivative_two - full_pair_sum) == 0

    first, second, third = sp.symbols("first second third", real=True)
    weights = sp.symbols("weight1 weight2 weight3", positive=True)
    columns = [sp.Matrix([value, 1 - value]) for value in (first, second, third)]
    complete_gram = sum((weights[j] * columns[j] * columns[j].T for j in range(3)), sp.zeros(2))
    exact_determinant = sum(weights[j] * weights[k]
                            * ((first, second, third)[j] - (first, second, third)[k])**2
                            for j in range(3) for k in range(j + 1, 3))
    assert sp.expand(complete_gram.det() - exact_determinant) == 0
    return {"both_original_inverse_readout_identities": True,
            "possible_zero_set_margin_sign": "delta/W>=1/4 under unproved inequality (4)",
            "both_full_thermal_orientations_cancel_symbolically": True,
            "all_period_distinct_coefficient_bounds": ["0<first<512/729<1", "second=-1", "third>390625/118098>3"],
            "complete_self_wronskian_pair_sum": True,
            "complete_derivative_gram_determinant_pair_sum": True,
            "all_nonzero_real_combinations_have_at_least_two_frequencies": True,
            "auxiliary_control_only": True,
            "additional_primary_groups": 0}


def main():
    record = json.loads((HERE / "staple_signed_review.json").read_text())
    assert record["reviewer"] == "ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension"
    assert record["reviewed_author"] == "ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance"
    assert record["input_commit"] == "b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b"
    assert record["input_tree"] == "7938aede45f4573d44e70b93839ba2247a109e24"
    assert record["additional_primary_groups"] == record["new_completion_credit"] == 0
    assert len(record["bindings"]) == 11
    for row in record["bindings"]:
        data = (PACKET / row["path"]).read_bytes()
        assert len(data) == row["bytes"] and sha256(data).hexdigest() == row["sha256"]
    assert sha256((HERE / "staple_signed_review.md").read_bytes()).hexdigest() == record["review_document_sha256"]
    assert sha256(Path(__file__).read_bytes()).hexdigest() == record["review_verifier_sha256"]
    assert independent_checks() == record["independent_checks"]
    print(json.dumps({"passed": True, "bindings_checked": 11,
                      "additional_primary_groups": 0, "auxiliary_implication_control_accepted": True,
                      "physical_integrated_origin_exclusion_certified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
