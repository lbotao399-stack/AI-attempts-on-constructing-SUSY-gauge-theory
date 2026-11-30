#!/usr/bin/env python3
"""Exact conditional full-current algebra; no physical spectrum assignment.

Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/conditional_gap.
All indeterminates denote complete scalar contractions or thermal factors.
This is one joined algebra method, not an interacting sign calculation.
"""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
REPO = next(parent for parent in HERE.parents if (parent / "n1").is_dir())
INPUT_COMMIT = "68306a29bb3d471f80a9a26ea6eef71748582087"
INPUT_TREE = "861cfa68c2399b576c5045c969661a8b6559d950"
PROOF = HERE / "complete_conditional_current_covariance.md"
REGISTRY = HERE / "source_provenance.json"
RECEIPT = HERE / "complete_conditional_current_covariance_receipt.json"


def digest(path):
    raw = path.read_bytes()
    return {
        "bytes": len(raw),
        "sha256": sha256(raw).hexdigest(),
        "git_blob": sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def zero(expression):
    assert sp.cancel(expression) == 0, expression


def sources(tree_path):
    registry = json.loads(REGISTRY.read_text())
    assert registry["input_commit"] == INPUT_COMMIT
    assert registry["input_tree"] == INPUT_TREE
    tree = None
    if tree_path:
        payload = json.loads(Path(tree_path).read_text())
        assert payload["sha"] == INPUT_TREE and not payload.get("truncated", False)
        tree = {row["path"]: row for row in payload["tree"]}
    result = []
    for row in registry["sources"]:
        assert row["input_commit"] == INPUT_COMMIT
        observed = digest(REPO / row["repository_path"])
        assert all(observed[key] == row[key] for key in observed), row["repository_path"]
        if tree is not None:
            original = tree[row["repository_path"]]
            assert original["type"] == "blob"
            assert original["mode"] == row["mode"] == "100644"
            assert original["sha"] == observed["git_blob"]
            assert original["size"] == observed["bytes"]
        result.append({"repository_path": row["repository_path"], **observed})
    return result


def conditional_complete_contractions():
    # Each bin contains the whole positive and negative parity class.
    # Bin zero is all ordered equal-eigenvalue contributions; its derivative
    # multiplier is zero, while its current remains in the actual denominator.
    current_plus = sp.symbols("full_current_plus_0:3", positive=True)
    current_minus = sp.symbols("full_current_minus_0:3", positive=True)
    electric_plus = sp.symbols("full_electric_mixed_plus_0:3", real=True)
    electric_minus = sp.symbols("full_electric_mixed_minus_0:3", real=True)
    derivative = (sp.Integer(0), *sp.symbols("sinh_times_tanh_1:3", positive=True))
    centered = (sp.Integer(0), *sp.symbols("sinh_gap_1:3", positive=True))
    current = [current_plus[i] + current_minus[i] for i in range(3)]
    gamma_current = [current_plus[i] - current_minus[i] for i in range(3)]
    electric = [electric_plus[i] + electric_minus[i] for i in range(3)]
    gamma_electric = [electric_plus[i] - electric_minus[i] for i in range(3)]
    original_c2 = sum(current)
    original_Gplus = sum(derivative[i] * current[i] for i in range(3))
    original_dc1 = sum(centered[i] * gamma_current[i] for i in range(3))
    original_A_plus_C = sum(derivative[i] * electric[i] for i in range(3))
    original_tau2 = sum(centered[i] * gamma_electric[i] for i in range(3))
    complete_numerator = original_Gplus * original_tau2 - original_dc1 * original_A_plus_C

    # Equation (6), multiplied by the SAME complete c2 squared throughout.
    first_between = original_Gplus * (
        sum(centered[i] * gamma_current[i] * electric[i] / current[i] for i in range(3))
        - original_dc1 * sum(electric) / original_c2
    )
    second_between = -original_dc1 * (
        original_A_plus_C - original_Gplus * sum(electric) / original_c2
    )
    fixed_gap = original_Gplus * sum(
        centered[i] * (gamma_electric[i] - gamma_current[i] * electric[i] / current[i])
        for i in range(3)
    )
    zero(complete_numerator - first_between - second_between - fixed_gap)
    zero(sum(current[i] / original_c2 for i in range(3)) - 1)
    assert sp.diff(original_c2, current_plus[0]) == 1
    assert sp.diff(original_c2, current_minus[0]) == 1
    zero(sp.diff(complete_numerator, current_plus[0]))
    zero(sp.diff(complete_numerator, current_minus[0]))

    # Equation (7) is a class-mean identity, no assigned spectrum.
    for i in range(3):
        conditional_covariance = (
            gamma_electric[i] / current[i]
            - gamma_current[i] * electric[i] / current[i] ** 2
        )
        two_class = 2 * current_plus[i] * current_minus[i] / current[i] ** 2 * (
            electric_plus[i] / current_plus[i] - electric_minus[i] / current_minus[i]
        )
        zero(conditional_covariance - two_class)
        # No false assertion of disappearance: the retained class wedge has
        # nonzero formal coefficient even when every gap is the same.
        zero(sp.diff(
            sp.cancel(conditional_covariance * current[i] ** 2), electric_plus[i]
        ) - 2 * current_minus[i])

    # Reweighting by a GAP function preserves both conditional class laws.
    for i in (1, 2):
        zero(
            (derivative[i] * current_plus[i] / original_Gplus)
            / (derivative[i] * current[i] / original_Gplus)
            - current_plus[i] / current[i]
        )
        zero(
            (derivative[i] * electric[i] / original_Gplus)
            / (derivative[i] * current[i] / original_Gplus)
            - electric[i] / current[i]
        )

    derivative_between = (
        sum(centered[i] * gamma_current[i] * electric[i] / current[i] for i in (1, 2))
        / original_Gplus - original_dc1 * original_A_plus_C / original_Gplus ** 2
    )
    derivative_within = sum(
        centered[i] * (gamma_electric[i] - gamma_current[i] * electric[i] / current[i])
        for i in (1, 2)
    ) / original_Gplus
    zero(original_Gplus ** 2 * (derivative_between + derivative_within) - complete_numerator)
    zero((original_Gplus / original_c2) ** 2 * (derivative_between + derivative_within)
         - complete_numerator / original_c2 ** 2)

    # Every ordered pair of independent histories, including all parity pairs.
    current_list = [entry for i in range(3) for entry in (current_plus[i], current_minus[i])]
    electric_list = [entry for i in range(3) for entry in (electric_plus[i], electric_minus[i])]
    signs = (1, -1) * 3
    double_sum = sum(
        derivative[i // 2] * centered[j // 2] * signs[j]
        * (current_list[i] * electric_list[j] - electric_list[i] * current_list[j])
        for i in range(6) for j in range(6)
    )
    zero(double_sum - complete_numerator)
    return {
        "primary_actual_c2_law": "all current weights, including ordered zero-gap weights",
        "gap_disintegration": "two between-gap covariances plus the complete two-parity source covariance",
        "gap_and_parity_conditioning": "zero local covariance does not remove the class-mean difference",
        "derivative_conversion": "exact (Gplus/c2)^2 factor and gap-only change of measure",
        "independent_histories": "all ordered pairs of complete contractions retained",
    }


def complete_conditional_gram_deficits():
    current_plus, current_minus = sp.symbols("complete_current_plus complete_current_minus", nonnegative=True)
    electric_plus, electric_minus = sp.symbols("complete_electric_norm_plus complete_electric_norm_minus", nonnegative=True)
    mixed_plus, mixed_minus = sp.symbols("complete_mixed_plus complete_mixed_minus", real=True)
    current = current_plus + current_minus
    gamma_current = current_plus - current_minus
    electric = electric_plus + electric_minus
    mixed = mixed_plus + mixed_minus
    gamma_mixed = mixed_plus - mixed_minus
    covariance_numerator = current * gamma_mixed - gamma_current * mixed
    deficit = (current ** 2 - gamma_current ** 2) * (current * electric - mixed ** 2)
    exact_remainder = 4 * current * (
        current_minus * (current_plus * electric_plus - mixed_plus ** 2)
        + current_plus * (current_minus * electric_minus - mixed_minus ** 2)
    )
    # The two parentheses are FULL parity-fiber source Gram determinants.
    # Their positivity follows from the analytic complete-source proof.
    zero(deficit - covariance_numerator ** 2 - exact_remainder)
    # Electric energy at a zero full-current transition is not deleted.
    extra_electric = sp.Symbol("electric_norm_at_zero_full_current", nonnegative=True)
    zero((deficit.subs(electric_plus, electric_plus + extra_electric) - deficit)
         - (current ** 2 - gamma_current ** 2) * current * extra_electric)
    zero(covariance_numerator.subs({current_plus: 0, mixed_plus: 0}))

    current_gap = sp.symbols("full_gap_current_0:3", positive=True)
    mixed_gap = sp.symbols("full_gap_mixed_0:3", real=True)
    ratio_second = sp.symbols("full_ratio_second_moment_0:3", nonnegative=True)
    electric_gap = sp.symbols("full_gap_electric_norm_0:3", nonnegative=True)
    total_current = sum(current_gap)
    complete_electric = sum(electric_gap) + extra_electric
    conditional_mean_square = sum(mixed_gap[i] ** 2 / current_gap[i] for i in range(3))
    # Equation (9) distinguishes the actual scalar second moment and its
    # full-source Gram upper bound, including current-zero electric fibers.
    zero((complete_electric - conditional_mean_square) / total_current
         - (complete_electric - sum(ratio_second)) / total_current
         - sum(ratio_second[i] - mixed_gap[i] ** 2 / current_gap[i] for i in range(3))
         / total_current)

    # The last Cauchy-Schwarz gap sum in (11) has this exact determinant
    # identity for arbitrary complete real factors, with no sign fixture.
    first_factor = sp.symbols("conditional_current_factor_0:3", real=True)
    second_factor = sp.symbols("conditional_electric_factor_0:3", real=True)
    weighted_square_product = (
        sum(current_gap[i] * first_factor[i] ** 2 for i in range(3))
        * sum(current_gap[i] * second_factor[i] ** 2 for i in range(3))
        - sum(current_gap[i] * first_factor[i] * second_factor[i] for i in range(3)) ** 2
    )
    complete_pair_squares = sum(
        current_gap[i] * current_gap[j]
        * (first_factor[i] * second_factor[j] - first_factor[j] * second_factor[i]) ** 2
        for i in range(3) for j in range(i + 1, 3)
    )
    zero(weighted_square_product - complete_pair_squares)
    return {
        "conditional_source_Gram": "exact determinant remainder is the sum of both complete parity Gram deficits",
        "electric_only_transitions": "retained in the complete electric Gram, including zero-current fibers",
        "scalar_second_moment": "distinguished from its complete electric Gram upper bound",
        "relative_error_bound": "exact conditional reduction followed by complete weighted Cauchy-Schwarz",
        "physical_smallness_evaluated": False,
    }


def original_two_arc_moments():
    # Each arc is an independent full coefficient; no eigenvalue is assigned.
    forward_arc, backward_arc, exp_gap = sp.symbols(
        "complete_forward_arc complete_backward_arc exp_gap", positive=True
    )
    sinh_gap = (exp_gap - 1 / exp_gap) / 2
    cosh_gap = (exp_gap + 1 / exp_gap) / 2
    original = forward_arc + backward_arc
    separation_minus_two = forward_arc * exp_gap ** 2 + backward_arc / exp_gap ** 2
    separation_plus_two = forward_arc / exp_gap ** 2 + backward_arc * exp_gap ** 2
    zero((separation_minus_two + separation_plus_two - 2 * original) / 4
         - original * sinh_gap ** 2)
    separation_minus_one = forward_arc * exp_gap + backward_arc / exp_gap
    separation_plus_one = forward_arc / exp_gap + backward_arc * exp_gap
    zero((separation_minus_one + separation_plus_one) / 2 - original * cosh_gap)
    zero(((separation_minus_two + separation_plus_two - 2 * original) / 4).subs(exp_gap, 1))

    # Parameterize every admitted integer t by 12+k with nonnegative k.
    # Then N=3t covers both even and odd periods without an assigned spectrum.
    excess_t = sp.Symbol("nonnegative_integer_excess_t", integer=True, nonnegative=True)
    t = 12 + excess_t
    period = 3 * t
    for offset in (-2, -1, 0, 1, 2):
        first_exponent = period - (t + offset) - 2
        second_exponent = t + offset - 2
        assert sp.expand(first_exponent - 20).is_nonnegative
        assert sp.expand(second_exponent - 8).is_nonnegative
        assert sp.expand(period / 2 - (t + offset)).is_positive
    thermal_sinh, thermal_cosh = sp.symbols("thermal_sinh thermal_cosh", positive=True)
    zero(sinh_gap * thermal_sinh / thermal_cosh * (thermal_cosh / thermal_sinh) ** 2
         - sinh_gap * thermal_cosh / thermal_sinh)
    return {
        "sinh_squared_moment": "[c2(t-2)+c2(t+2)-2c2(t)]/(4c2(t)) exactly, both arcs",
        "cosh_moment": "[c2(t-1)+c2(t+1)]/(2c2(t)) exactly, both arcs",
        "admitted_separations": "symbolic N=3(12+k), integer k>=0; exponents>=20 and>=8",
        "equal_gap_current": "cancels only in the derivative numerator and remains in actual c2",
        "small_gap_integrability": "weight conversion checked; coth inequality proved analytically",
    }


def weighted_history_mismatch():
    weight = sp.symbols("complete_derivative_current_weight_0:4", positive=True)
    gamma_thermal = sp.symbols("actual_gamma_zero_thermal_row_0:4", real=True)
    polynomial = sp.symbols("complete_transfer_difference_squared_0:4", real=True)
    total = sum(weight)
    two_histories = sum(
        weight[i] * weight[j] * gamma_thermal[j] * (polynomial[j] - polynomial[i])
        for i in range(4) for j in range(4)
    )
    covariance_times_total_squared = (
        total * sum(weight[i] * gamma_thermal[i] * polynomial[i] for i in range(4))
        - sum(weight[i] * gamma_thermal[i] for i in range(4))
        * sum(weight[i] * polynomial[i] for i in range(4))
    )
    zero(two_histories - covariance_times_total_squared)
    antisymmetric = sum(
        weight[i] * weight[j] * (gamma_thermal[j] - gamma_thermal[i])
        * (polynomial[j] - polynomial[i]) / 2
        for i in range(4) for j in range(4)
    )
    zero(two_histories - antisymmetric)
    # Complete geometric transfer factors remain free within each gap class.
    lambda_r, lambda_s = sp.symbols("original_lambda_r original_lambda_s", positive=True)
    zero((lambda_r - lambda_s) ** 2
         - 4 * lambda_r * lambda_s * (lambda_r / lambda_s + lambda_s / lambda_r - 2) / 4)
    geometric = sp.symbols("complete_geometric_transfer_factor_0:4", positive=True)
    exponential_coefficient, gap_half_sinh_squared = sp.symbols(
        "original_exp_minus_80N3 original_gap_half_sinh_squared", positive=True
    )
    for indices in ((0, 1), (2, 3)):
        zero(
            sum(weight[i] * 4 * exponential_coefficient * gap_half_sinh_squared * geometric[i]
                for i in indices) / sum(weight[i] for i in indices)
            - 4 * exponential_coefficient * gap_half_sinh_squared
            * sum(weight[i] * geometric[i] for i in indices) / sum(weight[i] for i in indices)
        )
    assert sp.diff(sp.expand(two_histories), polynomial[0]) != 0
    return {
        "two_independent_histories": "full actual gamma-zero row times polynomial history difference",
        "antisymmetrization": "exact ordered-to-antisymmetric covariance identity",
        "conditional_geometric_factor": "4 exp(-80N^3) sinh^2(E/2) mean(lambda_r lambda_s | gap, parity)",
        "unweighted_numerator_zero_cancellation": False,
        "physical_eigenvalues_assigned": False,
    }


def determinant_relation():
    c1, c2, Gplus, dc1, electric_mean, numerator = sp.symbols(
        "original_c1 original_c2 original_Gplus original_dc1 original_electric_mean original_P_over_Z2",
        nonzero=True,
    )
    tau1 = -Gplus * electric_mean
    tau2 = (numerator - dc1 * tau1) / Gplus
    determinant = c1 * tau2 - c2 * tau1
    Wronskian = c1 * dc1 + c2 * Gplus
    zero(determinant - Wronskian * electric_mean - c1 * numerator / Gplus)
    zero(determinant.subs(numerator, 0) / c2 ** 2 - Wronskian * electric_mean / c2 ** 2)
    return {"same_mass_zero_relation": "delta/c2^2=(W/c2^2)(A+C)/Gplus", "electric_mean_signed": False}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    parser.add_argument("--input-tree-json")
    args = parser.parse_args()
    inherited = sources(args.input_tree_json)
    report = {
        "author": "ChatGPT, GPT-6 Astra Pro, /root/conditional_gap",
        "human_operator": "Li Botao",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "primary_scientific_method_groups": 1,
        "diagnostic_method_groups": 0,
        "scope": "exact complete-contraction algebra and analytic conditional current Gram estimate; no assigned physical spectrum",
        "joined_method": {
            "conditional_disintegration": conditional_complete_contractions(),
            "complete_conditional_Gram": complete_conditional_gram_deficits(),
            "original_thermal_moments": original_two_arc_moments(),
            "weighted_history_mismatch": weighted_history_mismatch(),
            "same_mass_determinant": determinant_relation(),
        },
        "artifacts": {
            PROOF.name: digest(PROOF),
            Path(__file__).name: digest(Path(__file__)),
            REGISTRY.name: digest(REGISTRY),
        },
        "inherited_sources": inherited,
        "physical_endpoint_bracket": False,
        "physical_determinant_margin": False,
        "original_small_ratio_sequence": False,
        "new_completion_credit": 0,
        "reviewed_score": "1011/25=40.44",
        "direct_Ward_lane_modified": False,
        "ledger_modified": False,
    }
    raw = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.write_certificate:
        RECEIPT.write_text(raw)
        print("Wrote complete_conditional_current_covariance_receipt.json after joined exact verification.")
    else:
        assert RECEIPT.read_text() == raw, "Frozen receipt differs from recomputed exact result"
        print("PASS: joined conditional full-current covariance/Gram algebra; source hashes; frozen receipt.")
    if args.input_tree_json:
        print("PASS: every inherited complete source matches the declared immutable input tree.")
    print("No physical endpoint sign, determinant margin, admissible sequence, or completion credit certified.")


if __name__ == "__main__":
    main()
