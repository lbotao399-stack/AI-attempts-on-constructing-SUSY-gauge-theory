"""Private progress metric for the construction kernel. No scientific ledger writes."""
import argparse
import csv
import hashlib
import io
import json
import re
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
COVERAGE = RESEARCH / "overlap_construction_lean_coverage_20261230"
LEDGER = RESEARCH.parent / "milestones/ledger.json"
PINS = {
    LEDGER: "e39c7d74f1c539a5c70718b99a474a68bf8badbf0271f85dffbc466b1c5f979f",
    COVERAGE / "coverage.py": "ed17294952f33941f3defd613e2296071bca000aa7b8416ffecebe190e9a29b3",
    COVERAGE / "CLAUSES.tsv": "d5f865d2737236a3b11e0ef16d42338e9c84b3342eea2064428141246638dbff",
    COVERAGE / "witnesses.tsv": "44d85fd2a0b1f687221a118f7c388e7d747d7aeac2d69951fe9ba7c3a5c32c6a",
    HERE / "scope.tsv": "5fc9879fd2fb6e725fb44d8855d15088d2b4c3629979d576880ec92a1ad4baa7",
    HERE / "verify.py": "7b26c2e32c20a12034eb2693cdef7f58930c790377814d38c48ad2f521b5b4d0",
    HERE / "receipt.txt": "63671d32f7db389daf5ae8370819d28efe040097639c000a9bd7cf190693d463",
}
# Only the following suppliers and scope assignments have been inspected.
# No declaration discovery, file count or imported result can promote a gate.
CONNECTED = {
    "C04": ("proveSchurLaw",),
    "C03": ("proveScalarLaw", "proveNetworkLaw"),
    "C02": ("proveWeightedLaw",),
    "C01": ("proveFineLaw",),
    "C10": ("proveJointLaw",),
    "C06": ("proveIterationLaw",),
    "C05": ("proveBlockingLaw",),
    "C08": ("proveMassEndpoint",),
    "B06": ("proveRadiusLaw", "proveBoxLaw", "proveDressLaw"),
    "A01": ("provePrescription",),
    "A02": ("proveCompactGauge",),
    "A03": ("proveOrientation",),
    "A04": ("proveOrderedSources",),
    "A05": ("proveFullWeight",),
    "A06": ("proveAuxiliaryRemoval", "proveFullWeight"),
    "A07": ("proveNormalization",),
    "A08": ("proveHaarLaw",),
    "B01": ("proveLocalityLaw",),
    "B04": ("proveChartLaw", "proveTestLaw"),
    "B05": ("proveTestLaw", "proveChartLaw"),
}


# These suppliers carry clause-level results but no whole-gate credit.
COMPONENTS = {
    "C11": ("proveExchangeLaw",),
    "C07": ("proveQuarticLaw",),
    "B07": ("proveInfiniteVolume",),
    "B03": ("proveTimeLaw", "proveSmearLaw"),
    "A09": ("proveCenterLaw", "provePhysicalAxialLaw", "proveAxialLaw"),
}


def require(value, reason):
    if not value:
        raise ValueError(reason)


def walk(record, weight):
    children = record.get("credit_parts")
    if not children:
        yield record["id"], weight
        return
    parts = [(part, Fraction(part["credit_units"], record["credit_divisor"])) for part in children]
    require(sum(v for _, v in parts) == weight, record["id"])
    for child, part_weight in parts:
        yield from walk(child, part_weight)


def rows(path):
    return csv.DictReader(io.StringIO(path.read_text()), delimiter="\t")


def population():
    data = json.loads(LEDGER.read_bytes())
    ordered = [leaf for top in data["milestones"] for leaf in walk(top, Fraction(str(top["weight"])))]
    weights = dict(ordered)
    require(len(weights) == len(ordered) == 103 and sum(weights.values()) == 100, "gate weights")
    clauses, checked = defaultdict(set), defaultdict(set)
    for row in rows(COVERAGE / "CLAUSES.tsv"):
        gate, number = row["gate"], int(row["clause"])
        require(gate in weights and number not in clauses[gate], "duplicate or unknown clause")
        clauses[gate].add(number)
        if row["status"] == "conditional":
            require(row["witnesses"], "witness")
            checked[gate].add(number)
        else:
            require(row["status"] == "unmapped", "unknown coverage grade")
    require(set(clauses) == set(weights) and sum(map(len, clauses.values())) == 322, "clause population")
    require(sum(map(len, checked.values())) == 48, "component baseline")
    return weights, clauses, checked


def scope(clauses):
    proof = (HERE / "Su2Construction/Finite.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Regulated.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Microscopic.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Axial.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Temporal.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Spatial.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Thermodynamic.lean").read_text()
    proof += "\n" + (HERE / "Su2Mass/Proof.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Blocking.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Iteration.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Joint.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Fine.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Weighted.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Scalar.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Network.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Schur.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Quartic.lean").read_text()
    proof += "\n" + (HERE / "Su2Construction/Exchange.lean").read_text()
    require(not (CONNECTED.keys() & COMPONENTS.keys()), "ambiguous scope")
    reviewed = {**CONNECTED, **COMPONENTS}
    replay = (HERE / "Replay.lean").read_text()
    used = defaultdict(set)
    mapped = defaultdict(set)
    for row in rows(HERE / "scope.tsv"):
        gate, number, supplier = row["gate"], int(row["clause"]), row["supplier"]
        require(supplier in reviewed[gate] and number in clauses[gate], row)
        require(number not in mapped[gate] and len(row["scope"]) > 30, row)
        require(f"`XuGap.Su2Construction.{supplier}" in replay, supplier)
        definition = proof.split("theorem " + supplier + " ", 1)[1].split("\n\n", 1)[0]
        fields = set(re.findall(r"^  (\w+) := ", definition, re.M))
        require(row["fields"] and set(row["fields"].split()) <= fields, row)
        used[gate].add(supplier)
        mapped[gate].add(number)
    require(set(mapped) == set(reviewed), "missing gate")
    for g in reviewed:
        require(used[g] == set(reviewed[g]), "supplier coverage " + g)
        if g in CONNECTED:
            require(mapped[g] == clauses[g], "incomplete " + g)
    for name in ("proveBoxLaw", "proveRadiusLaw", "proveDressLaw",
                 "proveTestLaw", "proveTimeLaw", "proveChartLaw", "proveSmearLaw",
                 "proveThermalLaw", "proveThermalApproximation", "proveSquareLaw",
                 "square_integral", "square_partition", "square_kernel", "square_shift"):
        require(f"`Thermal.Su2Construction.{name}," in replay, name)
    for name in ("proveSpatialLimitLaw", "proveThermalLimitLaw", "proveSpatialTestLaw",
                 "proveCellTestLaw", "proveQuasilocalLaw", "proveMarginalLaw", "common_subsequence",
                 "two_extractions", "thermal_subsequence", "commonThermal.extended",
                 "spatialFamily.extended", "commonThermal.qdefect", "uniformLimit.dress"):
        require(f"`Thermal.Su2Construction.{name}," in replay, name)
    for name in ("vacuum_product", "partition_increasing", "partition_difference", "normalized_difference",
                 "variation", "stage_limit", "polynomial_rate", "mass_endpoint", "coefficient_array",
                 "array_limit", "saturated_endpoint", "residual_endpoint", "polynomial_endpoint"):
        require(f"`XuGap.Su2Construction.{name}," in replay, name)
    for name in ("proveHaarBlock", "proveAverageLaw", "proveMajoranaBlock", "proveImageLaw",
                 "coordinates_haar", "haar_formula", "all_fibers", "rebuild_solved",
                 "gaussian_contract", "gaussian_wick", "noise_berezin", "kernel_identity",
                 "translation", "average_orthogonal", "average_charge", "mean_gauge",
                 "block_density", "block_total", "retained", "image_read", "image_partition",
                 "image_sources", "image_measured", "saturated_image"):
        require(f"`XuGap.Su2Construction.Block.{name}," in replay, name)
    for name in ("provePathLaw", "proveDilationLaw", "proveCompositionLaw", "proveRetainedLaw",
                 "proveTransportLaw", "edges_walk", "edges_path", "edges_sign", "hierarchical_entry",
                 "hierarchical_orthogonal", "hierarchical_charge", "dilation_scale", "dilation_gauge",
                 "compose_pull", "chain_pull", "chain_translation", "chain_normalization", "chain_centered",
                 "split_kernel", "mixed_pair", "mixed_reverse", "split_image", "split_links", "split_average",
                 "History.entries", "nested_integral", "iterated_physical", "iterated_event", "inserted_fiber",
                 "inserted_integral", "trace_identity", "actual_bilinear", "microscopic_change",
                 "microscopic_ward", "current_identity", "chain_variation", "conditional_ward",
                 "conditional_change", "current_read", "divergence", "marked_change", "marked_ward",
                 "final_ward"):
        require(f"`XuGap.Su2Construction.Block.{name}," in replay, name)
    for name in ("proveExteriorLaw", "proveGaussianLaw", "proveDensityLaw", "proveSourceLaw",
                 "proveRescalingLaw", "exterior_separates", "exterior_mul", "uniform_separates",
                 "uniform_mul", "uniform_haar", "gaussian_contraction", "reference_ordered",
                 "transfer", "strict_radius", "conditional_bound", "tagged_bound", "push_physical",
                 "push_cost", "original", "actual_physical", "gauge_bound", "sharp_cost",
                 "loaded_physical", "recorded_physical", "complete_fiber", "complete_tower",
                 "back_chart", "degree_loss", "pair_matrix"):
        require(f"`XuGap.Su2Construction.Joint.{name}," in replay, name)
    for name in ("proveWilsonLaw", "proveCellLaw", "proveLiftLaw", "proveFineInverseLaw",
                 "sharp_chord", "face_chord", "closed_switch", "sharp_slack", "wilson_interval",
                 "shifted_overlap", "wilson_form", "gradient_upper", "line_identity", "cube_bound",
                 "all_cells", "inside", "tree_error", "error_square", "compare_norm", "cell_bound",
                 "all_admitted", "dimensions", "undo", "change_tests", "fine_part", "centered_action",
                 "actual_integral", "lifted_precision", "full_skew", "lifted_form", "accretive", "all_fibers"):
        require(f"`XuGap.Su2Construction.Fine.{name}," in replay, name)
    for name in ("proveLinkLaw", "proveConjugationLaw", "proveMarkLaw", "proveIdealLaw",
                 "true_reverse", "actual_reverse", "hop_actual", "hop_transpose", "wilson_actual",
                 "polarity_change", "route_length", "route_cell", "word_actual", "avg_actual",
                 "full_actual", "width_pos", "simultaneous", "separated_average", "separated_inverse",
                 "chart_inverse", "analytic_ball", "avg_control", "at_field", "loss_eq", "avg_path",
                 "marked_wilson", "marked_dirac", "marked_average", "marked_lift", "marked_majorana",
                 "marked_adjoint", "trace_wilson", "avg_response", "full_response", "inverse_response",
                 "marked_average_decay", "marked_inverse_decay", "response_cycle"):
        require(f"`XuGap.Su2Construction.Weighted.{name}," in replay, name)
    for name in ("provePositiveLaw", "proveFlatLaw", "proveExpansionLaw", "lifted_fixed", "segment_skew",
                 "segment_unit", "segment_real", "segment_positive", "positive", "lift_size", "log_bounds",
                 "flat_subtracted", "density_bound", "reassemble", "normalized_factor", "normalize_noise",
                 "det_jacobi", "series_deriv", "det_series", "relative_bound", "det_ratio", "relative_real",
                 "physical_series"):
        require(f"`XuGap.Su2Construction.Scalar.{name}," in replay, name)
    for name in ("proveRealChartLaw", "proveSeriesLaw", "proveRootedLaw", "span_skew",
                 "generator_norm", "move_reverse", "basis_bracket", "conjugation", "chart_adjoint",
                 "real_chart", "room", "relative_rows", "logarithm_local", "power_series",
                 "vertex_permutations", "homogeneous_sum", "rooted_tail", "first_four",
                 "uniform_vertices", "physical_power"):
        require(f"`XuGap.Su2Construction.Network.{name}," in replay, name)
    for name in ("proveGrassmannLaw", "proveModeLaw", "proveCoefficientLaw", "proveKernelLaw",
                 "proveOutputChartLaw", "full_source", "source_pair", "fine_integration", "fiber_image",
                 "forward", "backward", "nullity", "physical_unit", "word_bound", "all_coefficients",
                 "route_realized", "Budget.tail", "Budget.degree", "physical_blocks", "common_radius",
                 "chart_coefficients", "image_actual", "simultaneous"):
        require(f"`XuGap.Su2Construction.Schur.{name}," in replay, name)
    for name in ("proveConditionalLaw", "proveConnectedLaw", "provePhysicalLaw", "proveRowLaw",
                 "proveDifferenceLaw", "density_real", "density_pos", "partition_pos", "absent",
                 "connected_read", "unnormalized_four", "raw_four", "centered_four", "raw_split",
                 "connected_vertex", "repeated", "reconstruct", "physical_read", "field_identity",
                 "marginal", "marginal_ratio", "original_replicas", "covariance_row", "finite_bound",
                 "rooted_replica", "mixed_polarity", "change_massive", "entry_difference",
                 "solved_color", "fiber_response", "any_hybrid"):
        require(f"`XuGap.Su2Construction.Quartic.{name}," in replay, name)
    for name in ("proveTreeLaw", "proveGaugeIntegralLaw", "proveNonlinearLaw", "proveReplicaCriterion",
                 "retainTree_law", "restore_retainTree", "raw_measure", "shell_haar", "chart_inverse",
                 "admitted_chart", "physical_box", "interior_radius", "protected_face", "admit_ball",
                 "positive_near", "chart_borel", "physical_exponent", "chart_exact", "physical_word_chart",
                 "retained_chart", "slice_law", "chart_path", "exact_mean", "all_mean", "chartLink_lip",
                 "ad_chord", "link_error", "physical_energy", "weighted_fill", "region_fill", "weighted_lower",
                 "stiffness_lower", "stiffness_upper", "exact_error", "flat_error", "peierls",
                 "shared_parameters", "gauge_criterion"):
        require(f"`XuGap.Su2Construction.Exchange.{name}," in replay, name)
    return mapped


def calculate(weights, clauses, components, local, realized):
    require(set(realized) <= set(local) <= set(weights), "invalid supplier chain")
    buf = io.StringIO()
    writer = csv.writer(buf, delimiter="\t", lineterminator="\n")
    writer.writerow("gate weight component_slots clauses component_points local_points realized_points total".split())
    totals = [Fraction(0) for _ in range(3)]
    for g, w in weights.items():
        seen = components.get(g, set())
        require(seen <= clauses[g], g)
        if g in local:
            require(seen == clauses[g], "missing component " + g)
        part = [w * len(seen) / (10 * len(clauses[g])),
                w * 3 / 10 if g in local else Fraction(0),
                w * 4 / 10 if g in realized else Fraction(0)]
        totals = [x + y for x, y in zip(totals, part)]
        writer.writerow([g, w, len(seen), len(clauses[g]), *part, sum(part)])
    # No 20-point award path exists without a new independent full-theory proof check.
    writer.writerow(["TOTAL", sum(weights.values()), sum(map(len, components.values())),
                     sum(map(len, clauses.values())), *totals, sum(totals)])
    return buf.getvalue(), sum(totals)


def audit():
    for path, pin in PINS.items():
        require(hashlib.sha256(path.read_bytes()).hexdigest() == pin, f"review changed input {path}")
    cmd = [sys.executable, "-I", "-B", "-W", "error"]
    subprocess.run([*cmd, COVERAGE / "coverage.py", "--check"], check=True)
    subprocess.run([*cmd, HERE / "verify.py", "--sources-only"], check=True)
    receipt = (HERE / "receipt.txt").read_text()
    digest = hashlib.sha256((HERE / "sources.json").read_bytes()).hexdigest()
    require(receipt.rstrip().endswith("source lock " + digest), "wrong replayed sources")
    require("the kernel accepts XuGap.Su2Construction.exchange_construction : "
            "XuGap.Su2Construction.ExchangeConstruction" in receipt, "no replay")
    w, clauses, checked = population()
    _, baseline = calculate(w, clauses, checked, set(), set())
    require(baseline == Fraction(53, 24), "baseline")
    reviewed = scope(clauses)
    connected = set(CONNECTED)
    for g, numbers in reviewed.items():
        checked[g].update(numbers)
    table, score = calculate(w, clauses, checked, connected, connected)
    print(f"Research progress only. Baseline {baseline}, present {score} out of 100, "
          f"jointly proved gates {len(connected)}/103, full theorem 0/20.")
    return table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = audit()
    path = HERE / "score.tsv"
    if args.check:
        require(path.read_text() == expected, "stale score.tsv")
    else:
        path.write_text(expected)
