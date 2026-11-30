#!/usr/bin/env python3
"""Read-only frozen gate for the complete two-gap transition continuation.

Two primary exact groups and zero new diagnostic groups.
No positive actual-current row margin, signed endpoint or tuning is certified.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[4]
INPUT = "d2523fc3f19e31023578dde473d782831036443c"
TREE = "8f6df1afea6e9bf41b6636f923acabc8a212c36f"
WORKFLOW = ".github/workflows/b08-bv-two-gap-20261129.yml"
PRIMARY = (
    ("bands/verify_complete_actual_two_gap_bounds.py", 1,
     "bands/complete_actual_two_gap_bounds_receipt.json"),
    ("commutator/verify_full_density_propagated_commutators.py", 1,
     "commutator/full_density_propagated_commutators_receipt.json"),
)
REVIEWS = (
    ("reviews/root_commutator_review.json", "/root", "/root/staple_tensor_extension"),
    ("reviews/staple_bands_review.json", "/root/staple_tensor_extension", "/root/current_margin_audit"),
    ("reviews/current_margin_signed_review.json", "/root/current_margin_audit", "/root/signed_acceptance"),
)
REVIEW_PROGRAMS = (
    "reviews/verify_root_commutator_review.py",
    "reviews/verify_staple_bands_review.py",
    "reviews/verify_current_margin_signed_review.py",
)
PROTECTED = {
    "n1/milestones/ledger.json": "907edb7ca9bf348b5ca547bb87503470527a657d",
    "n1/milestones/B08_refinement_1_5.md": "1628fa0e681cff975e6491bd3547c0bd7790a360",
    "coordination/assessment.json": "378c320d152b09b8a3c6e5e20277fe6c76e2510b",
}


def read_json(path):
    return json.loads(path.read_text())


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def packet_paths():
    return {path.relative_to(HERE).as_posix() for path in HERE.rglob("*")
            if path.is_file() and "__pycache__" not in path.parts
            and path.suffix != ".pyc" and path.name != "verification_manifest.json"}


def check_row(path, row):
    raw = path.read_bytes()
    assert digest(raw) == row["sha256"], str(path)
    if "bytes" in row:
        assert len(raw) == row["bytes"], str(path)
    if "git_blob" in row:
        assert git_blob(raw) == row["git_blob"], str(path)
    return raw


def check_binding(row):
    target = REPOSITORY / row["repository_path"] if "repository_path" in row else HERE / row["path"]
    return check_row(target, row)


def check_manifest():
    manifest = read_json(HERE / "verification_manifest.json")
    assert manifest["input_commit"] == INPUT and manifest["input_tree"] == TREE
    assert manifest["primary_scientific_method_groups"] == 2
    assert manifest["new_diagnostic_method_groups"] == 0
    rows = manifest["files"]
    assert len({row["path"] for row in rows}) == len(rows)
    assert packet_paths() == {row["path"] for row in rows}
    for row in rows:
        check_row(HERE / row["path"], row)
    assert digest((REPOSITORY / WORKFLOW).read_bytes()) == manifest["workflow_sha256"]
    return manifest


def check_original_sources():
    source = read_json(HERE / "input_provenance.json")
    assert source["input_commit"] == INPUT and source["input_tree"] == TREE
    copies, inherited = source["source_copies"], source["inherited_repository_inputs"]
    assert len(copies) == 15 and len(inherited) == 7
    paths, blobs = set(), set()
    for row in copies + inherited:
        raw = check_row(REPOSITORY / row["repository_path"], row)
        if "copy" in row:
            assert raw == (HERE / row["copy"]).read_bytes(), row["copy"]
        paths.add(row["repository_path"])
        blobs.add(row["git_blob"])
    assert len(paths) == source["original_source_paths"] == 17
    assert len(blobs) == source["unique_original_source_blobs"] == 16
    assert source["complete_input_tree_leaves"] == 4420
    assert {row["path"]: row["git_blob"] for row in source["protected_original_files"]} == PROTECTED
    for row in source["protected_original_files"]:
        check_row(REPOSITORY / row["path"], row)
    assert source["direct_ward"] == {
        "pr": 227, "head": "9696f48a5e17299b1bb838ff9c895072f864f1db",
        "branch": "work/149-adjoint-force-20261129", "changed": False}
    assert source["actual_c2_normalization_replaced"] is False
    assert source["original_physical_source_replaced"] is False
    return {"source_copies": len(copies), "inherited_repository_inputs": len(inherited),
            "distinct_original_paths": len(paths), "distinct_original_blobs": len(blobs),
            "protected_original_files": len(PROTECTED)}


def agent_name(text):
    found = re.search(r"/root(?:/[a-z0-9_]+)*", text)
    assert found, text
    return found.group(0)


def check_reviews():
    count = 0
    for relative, reviewer, author in REVIEWS:
        record = read_json(HERE / relative)
        assert record["input_commit"] == INPUT and record["input_tree"] == TREE
        assert record["new_completion_credit"] == record["additional_primary_groups"] == 0
        assert agent_name(record["reviewer"]) == reviewer
        assert agent_name(record["reviewed_author"]) == author
        assert reviewer != author
        assert len(record["bindings"]) >= 4
        for row in record["bindings"]:
            check_binding(row)
            count += 1
        if "review_document_sha256" in record:
            assert digest((HERE / relative).with_suffix(".md").read_bytes()) == record["review_document_sha256"]
    scope = (HERE / "reviews/current_margin_commutator_scope.md").read_text()
    assert "/root/current_margin_audit" in scope
    for path in ("commutator/full_density_propagated_commutators.md",
                 "commutator/verify_full_density_propagated_commutators.py",
                 "commutator/source_provenance.json",
                 "commutator/full_density_propagated_commutators_receipt.json"):
        assert digest((HERE / path).read_bytes()) in scope
        count += 1
    coordinator = read_json(HERE / "reviews/root_commutator_review.json")
    assert coordinator["coordinator_authorship_contributions"]
    assert coordinator["author_independent_analytic_scope_review"] == "reviews/current_margin_commutator_scope.md"
    return count


def method_groups(record):
    values = [record[name] for name in (
        "primary_exact_method_groups", "primary_scientific_method_groups",
        "primary_method_groups") if name in record]
    assert values and len(set(values)) == 1
    return values[0]


def check_receipts():
    records = []
    for program, groups, receipt in PRIMARY:
        record = read_json(HERE / receipt)
        assert record["input_commit"] == INPUT and record["input_tree"] == TREE
        assert record.get("passed", record.get("status") == "passed")
        assert method_groups(record) == groups
        assert record["new_completion_credit"] == 0
        proof = Path(program).with_name(Path(program).name.removeprefix("verify_")).with_suffix(".md")
        provenance = HERE / Path(program).parent / "source_provenance.json"
        if program.startswith("bands/"):
            assert record["verifier_sha256"] == digest((HERE / program).read_bytes())
            assert record["proof_sha256"] == digest((HERE / proof).read_bytes())
            assert record["provenance_sha256"] == digest(provenance.read_bytes())
        else:
            check_row(HERE / program, record["verifier"])
            check_row(HERE / proof, record["proof"])
            check_row(provenance, record["provenance"])
        records.append(record)
    for name in ("actual_current_relative_exponential_transition_moment_proved",
                 "actual_current_relative_low_high_derivative_tails_proved",
                 "complete_magnetic_two_orientation_band_bound_proved",
                 "complete_electric_and_shifted_source_tail_bounds_proved",
                 "improved_integrated_negative_electric_row_bound_proved"):
        assert records[0][name] is True
    for name in ("new_positive_located_shifted_square_lower_certified",
                 "physical_positive_band_dominance_certified",
                 "physical_positive_electric_row_margin_certified",
                 "physical_determinant_margin_certified",
                 "physical_numerator_endpoints_established",
                 "original_admissible_small_ratio_family_certified",
                 "actual_current_c2_normalization_replaced"):
        assert records[0][name] is False
    assert records[0]["physical_integrals_evaluated"] == 0
    assert records[1]["both_ordered_transfer_commutators_retained"] is True
    for name in ("positive_actual_electric_row_margin_certified",
                 "physical_transition_band_lower_weight_certified",
                 "actual_current_normalization_replaced"):
        assert records[1][name] is False
    constants = records[1]["complete_gaussian_source_and_kernel_group"]["ordered_kernel_and_uniform_constants"]
    assert constants["strict_logarithmic_density_integer_upper_bound"] == 157
    assert constants["strict_electric_kernel_integer_coefficient"] == 1494
    assert constants["both_full_source_derivative_signs"] == [-1, -1]
    assert constants["actual_electric_relative_bound_inferred"] is False
    return sum(method_groups(record) for record in records)


def check_acceptance():
    decision = read_json(HERE / "acceptance/acceptance_decision.json")
    assert decision["input_commit"] == INPUT and decision["input_tree"] == TREE
    assert decision["reviewed_score"] == "1011/25"
    assert decision["new_completion_credit"] == 0
    assert decision["primary_scientific_method_groups"] == 2
    for name in ("physical_current_margin_certified", "physical_origin_exclusion_certified",
                 "physical_numerator_endpoints_established", "physical_tuning_certified"):
        assert decision[name] is False, name
    rows = decision["bindings"]
    actual = set()
    for row in rows:
        check_binding(row)
        actual.add(("repository", row["repository_path"]) if "repository_path" in row
                   else ("packet", row["path"]))
    expected = {("packet", path) for path in packet_paths()
                if path != "acceptance/acceptance_decision.json"}
    expected.add(("repository", WORKFLOW))
    assert len(actual) == len(rows) and actual == expected
    canonical = read_json(HERE / "acceptance/canonical_input_audit.json")
    assert canonical["input_commit"] == INPUT and canonical["input_tree"] == TREE
    assert canonical["atomic_leaves"] == 86
    assert canonical["route_totals"] == {
        "native_original": "25", "native_corners": "26", "wilson_majorana": "1011/25"}
    for name in ("criteria_changed", "ledger_changed", "assessment_changed",
                 "direct_ward_changed", "bv_qme_and_direct_ward_histories_merged"):
        assert canonical[name] is False, name
    return len(rows)


def replay():
    result = []
    for relative, groups, receipt in PRIMARY:
        command = [sys.executable, "-I", "-B", str(HERE / relative)]
        completed = subprocess.run(command, cwd=REPOSITORY, text=True,
                                   capture_output=True, check=True, timeout=180)
        record = json.loads(completed.stdout)
        assert record.get("passed", record.get("status") == "passed")
        assert method_groups(record) == groups
        if relative.startswith("bands/"):
            assert record == read_json(HERE / receipt)
        if relative.startswith("commutator/"):
            assert record == {
                "passed": True, "primary_exact_method_groups": 1,
                "original_inputs_checked": 7, "complete_Fock_occupations": 64,
                "actual_electric_relative_bound_inferred": False,
                "physical_transition_band_lower_weight_certified": False}
        result.append({"program": relative, "primary_groups": groups,
                       "exit_code": completed.returncode, "stdout_sha256": digest(completed.stdout.encode())})
    for relative in REVIEW_PROGRAMS:
        completed = subprocess.run([sys.executable, "-I", "-B", str(HERE / relative)],
                                   cwd=REPOSITORY, text=True, capture_output=True,
                                   check=True, timeout=180)
        record = json.loads(completed.stdout)
        assert record.get("passed", record.get("status") == "passed")
        assert record.get("additional_primary_groups", 0) == 0
        if relative == "reviews/verify_root_commutator_review.py":
            assert record == read_json(HERE / "reviews/root_commutator_review_replay.json")
        if relative == "reviews/verify_staple_bands_review.py":
            assert record == {
                "passed": True, "review_bindings_checked": 10,
                "additional_primary_groups": 0,
                "positive_prescribed_middle_band_lower_inferred": False}
        if relative == "reviews/verify_current_margin_signed_review.py":
            assert record == read_json(HERE / "reviews/current_margin_signed_review.json")
        result.append({"program": relative, "primary_groups": 0,
                       "exit_code": completed.returncode, "stdout_sha256": digest(completed.stdout.encode())})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    assert importlib.metadata.version("sympy") == "1.14.0"
    assert importlib.metadata.version("mpmath") == "1.3.0"
    manifest = check_manifest()
    source_result = check_original_sources()
    review_bindings = check_reviews()
    groups = check_receipts()
    acceptance_bindings = check_acceptance()
    assert groups == 2
    replays = replay() if args.replay else []
    assert check_manifest() == manifest
    assert check_original_sources() == source_result
    assert check_reviews() == review_bindings
    assert check_receipts() == groups
    assert check_acceptance() == acceptance_bindings
    print(json.dumps({
        "passed": True, "input_commit": INPUT, "input_tree": TREE,
        "frozen_packet_files": len(manifest["files"]), **source_result,
        "distinct_component_scope_reviews": 3, "bound_calculation_review_records": len(REVIEWS),
        "coordinator_authorship_contributions_disclosed": True, "review_bindings": review_bindings,
        "acceptance_bindings": acceptance_bindings,
        "primary_scientific_method_groups": groups,
        "replayed_primary_method_groups": sum(row["primary_groups"] for row in replays),
        "replays": replays, "all_replays_read_only": True,
        "complete_actual_current_relative_two_gap_bounds_certified": True,
        "complete_integrated_negative_electric_row_bound_certified": True,
        "complete_ordered_density_and_kernel_coefficient_bounds_certified": True,
        "inherited_traced_contact_centered_derivative_zero_retained": True,
        "new_diagnostic_method_groups": 0,
        "positive_physical_shifted_square_band_lower_certified": False,
        "actual_electric_relative_commutator_bound_certified": False,
        "positive_actual_electric_row_margin_certified": False,
        "physical_current_margin_certified": False,
        "physical_origin_exclusion_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_tuning_certified": False,
        "reviewed_score": "1011/25=40.44", "new_completion_credit": 0,
        "direct_ward_and_ledger_unchanged": True,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
