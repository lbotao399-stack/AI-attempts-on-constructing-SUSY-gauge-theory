#!/usr/bin/env python3
"""Read-only frozen gate for the complete signed variational continuation.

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
INPUT = "dd7e11c123c06a6d04a54d472648f33054741565"
TREE = "5c256ff2f6a82e277b54bfe3851b45d70871029d"
WORKFLOW = ".github/workflows/b08-bv-variational-20261130.yml"
EXTERNAL = (WORKFLOW, "n1/research/INDEX.md", "docs/maintenance/research_index.py")
PRIMARY = (
    ("trial/verify_complete_polynomial_trial.py", 1,
     "trial/complete_polynomial_trial_receipt.json"),
    ("interference/verify_complete_filtered_signed_interference.py", 1,
     "interference/complete_filtered_signed_interference_receipt.json"),
)
REVIEWS = (
    ("reviews/root_interference_review.json", "/root", "/root/staple_tensor_extension"),
    ("reviews/staple_trial_review.json", "/root/staple_tensor_extension", "/root/current_margin_audit"),
    ("reviews/current_margin_signed_review.json", "/root/current_margin_audit", "/root/signed_acceptance"),
)
REVIEW_PROGRAMS = (
    "reviews/verify_root_interference_review.py",
    "reviews/verify_staple_trial_review.py",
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
    assets = manifest["external_repository_files"]
    assert {row["repository_path"] for row in assets} == set(EXTERNAL)
    assert len(assets) == len(EXTERNAL)
    for row in assets:
        check_row(REPOSITORY / row["repository_path"], row)
    assert git_blob((REPOSITORY / EXTERNAL[2]).read_bytes()) == "70243668d5722edf9e7b4619456a37fcbf0571f8"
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
    assert source["complete_input_tree_leaves"] == 4467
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
    scope = (HERE / "reviews/signed_acceptance_interference_scope.md").read_text()
    assert "/root/signed_acceptance" in scope
    for path in ("interference/complete_filtered_signed_interference.md",
                 "interference/verify_complete_filtered_signed_interference.py",
                 "interference/source_provenance.json",
                 "interference/complete_filtered_signed_interference_receipt.json"):
        assert digest((HERE / path).read_bytes()) in scope
        count += 1
    coordinator = read_json(HERE / "reviews/root_interference_review.json")
    assert coordinator["coordinator_authorship_contributions"]
    assert coordinator["author_independent_analytic_scope_review"] == "reviews/signed_acceptance_interference_scope.md"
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
        check_row(HERE / program, record["verifier"])
        check_row(HERE / proof, record["proof"])
        check_row(provenance, record["provenance"])
        assert record["ward_and_ledger_unchanged"] is True
        records.append(record)
    trial, interference = records
    for name in ("full_original_source_density_and_contacts_retained",
                 "both_original_thermal_arcs_retained"):
        assert trial[name] is True
    for name in ("physical_variational_margin_certified",
                 "physical_current_normalization_replaced",
                 "physical_determinant_margin_certified",
                 "physical_numerator_endpoint_certified",
                 "original_admissible_small_ratio_sequence_certified",
                 "physical_histories_identified",
                 "physical_states_or_common_momenta_omitted",
                 "new_physical_source_or_mass_prescription"):
        assert trial[name] is False
    assert trial["physical_integrals_evaluated"] == 0
    group = trial["complete_polynomial_trial_and_magnetic_moment_group"]
    assert group["variational_cancellation"]["entire_electric_cross_term_cancelled"] is True
    assert group["complete_sewing"]["explicit_direction_coefficient"] == "exp(-80*N**3)"
    assert group["complete_sewing"]["squared_direction_coefficient"] == "exp(-160*N**3)"
    assert group["complete_magnetic_moments"]["both_magnetic_row_orientations_used_once"] is True
    for name in ("original_actual_c2_and_both_commutators_retained",
                 "original_Pfaffian_sources_contacts_arcs_histories_retained",
                 "scalar_potential_shortcut_excluded"):
        assert interference[name] is True
    for name in ("physical_signed_interference_value_certified",
                 "positive_physical_variational_excess_certified",
                 "physical_endpoint_or_determinant_margin_certified",
                 "physical_thermal_norm_replaced_by_tangent_tensor"):
        assert interference[name] is False
    assert interference["fixed_trial_coefficient"] == "exp(-80*N**3)"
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
    expected.update(("repository", path) for path in EXTERNAL)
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
        completed = subprocess.run([sys.executable, "-I", "-B", str(HERE / relative)],
                                   cwd=REPOSITORY, text=True, capture_output=True,
                                   check=True, timeout=180)
        record = json.loads(completed.stdout)
        assert record.get("passed", record.get("status") == "passed")
        assert method_groups(record) == groups
        if relative.startswith("trial/"):
            assert record == read_json(HERE / receipt)
        else:
            assert record == {
                "passed": True, "primary_exact_method_groups": 1,
                "original_inputs_checked": 8,
                "complete_tangent_tensor_average": 9,
                "complete_admitted_character_tensor_square": "81/4",
                "positive_physical_variational_excess_certified": False}
        result.append({"program": relative, "primary_groups": groups,
                       "exit_code": completed.returncode,
                       "stdout_sha256": digest(completed.stdout.encode())})
    for relative in REVIEW_PROGRAMS:
        completed = subprocess.run([sys.executable, "-I", "-B", str(HERE / relative)],
                                   cwd=REPOSITORY, text=True, capture_output=True,
                                   check=True, timeout=180)
        record = json.loads(completed.stdout)
        assert record.get("passed", record.get("status") == "passed")
        assert record["additional_primary_groups"] == 0
        if relative == "reviews/verify_root_interference_review.py":
            assert record == read_json(HERE / "reviews/root_interference_review_replay.json")
        if relative == "reviews/verify_staple_trial_review.py":
            assert record == {"passed": True, "review_bindings_checked": 13,
                              "original_source_copies_checked": 7, "additional_primary_groups": 0,
                              "physical_variational_margin_certified": False}
        if relative == "reviews/verify_current_margin_signed_review.py":
            assert record == read_json(HERE / "reviews/current_margin_signed_review.json")
        result.append({"program": relative, "primary_groups": 0,
                       "exit_code": completed.returncode,
                       "stdout_sha256": digest(completed.stdout.encode())})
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
        "complete_polynomial_trial_and_all_norm_cross_terms_certified": True,
        "complete_integrated_first_and_second_magnetic_moment_bounds_certified": True,
        "complete_actual_current_normalized_trial_norm_bound_certified": True,
        "exact_signed_Wilson_sinh_pairing_retained": True,
        "complete_scalar_potential_integrability_obstruction_certified": True,
        "tangent_tensor_used_as_thermal_norm": False,
        "both_ordered_commutators_and_paired_source_contacts_retained": True,
        "independent_longitudinal_histories_and_gamma0_weights_retained": True,
        "primary_group_count_inherited_from_previous_packet": 0,
        "maintenance_assets_bound": 2,
        "existing_workstream_pull_request": 239,
        "positive_physical_variational_excess_certified": False,
        "physical_signed_interference_value_certified": False,
        "original_admissible_small_ratio_sequence_certified": False,
        "new_diagnostic_method_groups": 0,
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
