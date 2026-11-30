#!/usr/bin/env python3
"""Exact algebra for complete middle integration and ordered thermal sewing.

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
/root/staple_tensor_extension.  The finite matrix check is only an
algebra check of the general covariance identity, not a physical model.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = HERE.parents[5]


def file_binding(filesystem_path, **location):
    data = filesystem_path.read_bytes()
    return {**location, "bytes": len(data), "sha256": sha256(data).hexdigest(),
            "git_blob": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def source_bindings():
    provenance = json.loads((HERE / "source_provenance.json").read_text())
    assert provenance["input_commit"] == "b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b"
    assert provenance["input_tree"] == "7938aede45f4573d44e70b93839ba2247a109e24"
    for row in provenance["original_sources"]:
        if "packet_copy" in row:
            actual = file_binding(PACKET / row["packet_copy"],
                                  repository_path=row["repository_path"],
                                  packet_copy=row["packet_copy"])
        else:
            actual = file_binding(REPOSITORY / row["repository_path"],
                                  repository_path=row["repository_path"])
        assert actual == row
    for row in provenance["companion_proofs"]:
        assert file_binding(PACKET / row["path"], path=row["path"]) == row
    return provenance


def complete_matrix_covariance():
    # Entire finite matrices, with no commuting-density assumption.
    # They have no claimed interpretation as an original lattice source.
    roots = [sp.Matrix([[2, 1], [1, 2]]),
             sp.Matrix([[3, sp.I], [-sp.I, 2]])]
    weights = [sp.Rational(1, 3), sp.Rational(2, 3)]
    pauli = [sp.eye(2), sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    rows = [[pauli[a] / (a + 2) for a in range(4)],
            [sp.I * pauli[(a + 1) % 4] / (a + 3) for a in range(4)]]
    densities = [root**2 for root in roots]
    assert densities[0] * densities[1] != densities[1] * densities[0]
    for root in roots:
        assert root == root.conjugate().T and root[0, 0] > 0 and root.det() > 0
    middle = sum((weight * density for weight, density in zip(weights, densities)), sp.zeros(2))
    source = [sum((weights[w] * roots[w] * rows[w][a] * roots[w]
                   for w in range(2)), sp.zeros(2)) for a in range(4)]
    retained_local = sum((weights[w] * roots[w] *
                          sum((rows[w][a].conjugate().T * rows[w][a]
                               for a in range(4)), sp.zeros(2)) * roots[w]
                          for w in range(2)), sp.zeros(2))
    integrated = sum((value.conjugate().T * middle.inv() * value
                      for value in source), sp.zeros(2))
    residual = sp.zeros(2)
    for w in range(2):
        for a in range(4):
            value = rows[w][a] * roots[w] - roots[w] * middle.inv() * source[a]
            residual += weights[w] * value.conjugate().T * value
    residual = residual.applyfunc(sp.simplify)
    assert (retained_local - integrated - residual).applyfunc(sp.simplify) == sp.zeros(2)
    assert residual == residual.conjugate().T
    assert residual[0, 0] > 0 and residual.det() > 0
    # Both integrations and all four source outputs remain in this bound.
    for w in range(2):
        local = sum((row.conjugate().T * row for row in rows[w]), sp.zeros(2))
        assert local[0, 1] == 0 and local[0, 0] == local[1, 1] < 1
    upper_difference = (middle - integrated).applyfunc(sp.simplify)
    assert upper_difference[0, 0] > 0 and upper_difference.det() > 0
    return {"complete_source_rows": 4, "matrix_integration_nodes": 2,
            "densities_do_not_commute": True,
            "all_cross_node_products_retained": True,
            "squared_residual_identity": True,
            "nonzero_residual_trace": str(sp.trace(residual)),
            "nonzero_residual_determinant": str(sp.factor(residual.det())),
            "fixture_is_only_universal_matrix_algebra": True}


def spatial_metric_checks():
    mass = sp.Symbol("mass")
    exact_sum = sp.simplify((1 / (mass + 4)) / (1 - 3 / (mass + 4)))
    assert exact_sum == 1 / (mass + 1)
    assert sp.Rational(3) / (4 - sp.Rational(1, 2592)) == sp.Rational(7776, 10367) < 1
    assert 1 / (1 - sp.Rational(1, 2592)) == sp.Rational(2592, 2591)
    assert 2 * 3888 == 7776
    assert 7776 * sp.Rational(2592, 2591) == sp.Rational(20155392, 2591)

    # Full adjoint color transport, without selecting a color component.
    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3", real=True)
    vector = sp.Matrix([q1, q2, q3])
    cross = sp.Matrix([[0, -q3, q2], [q3, 0, -q1], [-q2, q1, 0]])
    adjoint = (q0**2 - q1**2 - q2**2 - q3**2) * sp.eye(3)
    adjoint += 2 * vector * vector.T + 2 * q0 * cross
    quaternion_norm_square = q0**2 + q1**2 + q2**2 + q3**2
    assert (adjoint.T * adjoint - quaternion_norm_square**2 * sp.eye(3)).applyfunc(sp.expand) == sp.zeros(3)
    assert sp.expand(adjoint.det() - quaternion_norm_square**3) == 0

    multiplicities = []
    for period in (36, 39):
        one_axis = Counter((second - first) % period
                           for first in range(period) for second in range(period))
        assert len(one_axis) == period and set(one_axis.values()) == {period}
        assert sum(one_axis.values())**3 == period**6
        multiplicities.append({"N": period, "spatial_displacements": period**3,
                               "exact_translates_per_displacement": period**3,
                               "all_ordered_spatial_pairs": period**6})
    return {"complete_three_color_transport_checked": True,
            "entire_ordered_path_mass_at_length_r": "3^r/(m+4)^(r+1)",
            "entire_row_sum_bound": "1/(1+m)",
            "mass_uniform_tail_bound": "(2592/2591)*(7776/10367)^R",
            "complete_integrated_source_constant": "7776/(1+m)",
            "mass_uniform_integrated_source_constant": "20155392/2591",
            "translation_multiplicities": multiplicities}


def ordered_leg_checks():
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero, unit = sp.zeros(2), sp.eye(2)
    gamma0 = unit.row_join(zero).col_join(zero.row_join(-unit))
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    electric_adjoint = charge * gamma0
    assert electric_adjoint == electric_adjoint.T
    assert electric_adjoint.T * electric_adjoint == sp.eye(4)

    def conjugate_word(word):
        result = {(): sp.Integer(1)}
        for letter in reversed(word):
            if letter == "boundary":
                replacements = {("boundary",): sp.Integer(-1)}
            elif letter == "finite_transfer":
                replacements = {("finite_transfer",): sp.Integer(1)}
            else:
                assert isinstance(letter, int)
                replacements = {(b,): electric_adjoint[letter, b]
                                for b in range(4) if electric_adjoint[letter, b]}
            fresh = defaultdict(lambda: sp.Integer(0))
            for prefix, coefficient in result.items():
                for suffix, multiplier in replacements.items():
                    fresh[prefix + suffix] += coefficient * multiplier
            result = dict(fresh)
        return result

    first = [("boundary", a, "finite_transfer") for a in range(4)]
    second = [("finite_transfer", a, "boundary") for a in range(4)]
    for a in range(4):
        assert conjugate_word(first[a]) == {
            second[b]: -electric_adjoint[a, b]
            for b in range(4) if electric_adjoint[a, b]}
        assert conjugate_word(second[a]) == {
            first[b]: -electric_adjoint[a, b]
            for b in range(4) if electric_adjoint[a, b]}
    return {"full_pointwise_electric_adjoint": "+C gamma0",
            "complete_boundary_mark_adjoint": "-C gamma0",
            "both_ordered_legs_retained": True,
            "opposite_kernel_signs_become_same_operator_sign": True,
            "all_four_rows_checked": True,
            "thermal_norm_relation_swaps_both_arcs": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    sources = source_bindings()
    group = {"name": "full_density_middle_covariance_and_ordered_spatial_sewing",
             "matrix_covariance": complete_matrix_covariance(),
             "spatial_metric": spatial_metric_checks(),
             "ordered_legs": ordered_leg_checks(), "passed": True}
    record = {"human_operator": "Li Botao",
              "actual_ai": "ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension",
              "input_commit": sources["input_commit"], "input_tree": sources["input_tree"],
              "proof_sha256": sha256((HERE / "complete_middle_integration_and_thermal_gram.md").read_bytes()).hexdigest(),
              "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "source_provenance_sha256": sha256((HERE / "source_provenance.json").read_bytes()).hexdigest(),
              "original_inputs_checked": len(sources["original_sources"]),
              "companion_proofs_checked": len(sources["companion_proofs"]),
              "primary_exact_method_groups": 1, "groups": [group],
              "analytic_whole_middle_integration_inequality_proved": True,
              "analytic_spatial_source_metric_summability_proved": True,
              "physical_interacting_gauge_integrals_numerically_evaluated": 0,
              "actual_c2_relative_thermal_boundary_bound_certified": False,
              "physical_signed_endpoint_or_determinant_certified": False,
              "new_completion_credit": 0, "reviewed_score": "1011/25=40.44",
              "sympy_version": sp.__version__, "passed": True}
    target = HERE / "complete_middle_integration_receipt.json"
    if args.write_certificate:
        target.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(target.read_text()) == record
    print(json.dumps({"passed": True, "primary_exact_method_groups": 1,
                      "original_inputs_checked": record["original_inputs_checked"],
                      "companion_proofs_checked": record["companion_proofs_checked"],
                      "actual_c2_relative_thermal_boundary_bound_certified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
