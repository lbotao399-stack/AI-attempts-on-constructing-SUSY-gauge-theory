#!/usr/bin/env python3
"""Read-only frozen gate for the complete momentum-Gram continuation.

Three primary exact method groups. The all-momentum current theorem
does not certify the remaining actual-current thermal margin or tuning.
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
INPUT = "241518db6c7078a89101b7c955c6997ca5dba7c6"
TREE = "05b46f992853aaa063f029d7cc6b3f994bc1ae9e"
WORKFLOW = ".github/workflows/b08-bv-momentum-gram-20261129.yml"
PRIMARY = (
    ("momentum/verify_complete_equal_momentum_thermal_gram.py", 1,
     "momentum/complete_equal_momentum_thermal_gram_receipt.json"),
    ("comparison/verify_complete_endpoint_principal_comparison.py", 1,
     "comparison/complete_endpoint_principal_comparison_receipt.json"),
    ("signed/verify_complete_momentum_signed_ward_relation.py", 1,
     "signed/complete_momentum_signed_ward_relation_receipt.json"),
)
REVIEWS = (
    ("reviews/root_momentum_review.json", "/root", "/root/staple_tensor_extension"),
    ("reviews/staple_comparison_review.json", "/root/staple_tensor_extension", "/root/current_margin_audit"),
    ("reviews/current_margin_signed_review.json", "/root/current_margin_audit", "/root/signed_acceptance"),
)
REVIEW_PROGRAMS = (
    "reviews/verify_root_momentum_review.py",
    "reviews/verify_staple_comparison_review.py",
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
    assert manifest["primary_scientific_method_groups"] == 3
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
    assert len(copies) == 12 and len(inherited) == 6
    paths, blobs = set(), set()
    for row in copies + inherited:
        raw = check_row(REPOSITORY / row["repository_path"], row)
        if "copy" in row:
            assert raw == (HERE / row["copy"]).read_bytes(), row["copy"]
        paths.add(row["repository_path"])
        blobs.add(row["git_blob"])
    assert len(paths) == source["original_source_paths"] == 15
    assert len(blobs) == source["unique_original_source_blobs"] == 14
    assert source["complete_input_tree_leaves"] == 4328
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
        program_hash = record.get("program_sha256", record.get("script_sha256", record.get("verifier_sha256")))
        assert program_hash == digest((HERE / program).read_bytes())
        proof = Path(program).with_name(Path(program).name.removeprefix("verify_")).with_suffix(".md")
        assert record["proof_sha256"] == digest((HERE / proof).read_bytes())
        provenance_hash = record.get("source_provenance_sha256", record.get("provenance_sha256"))
        assert provenance_hash == digest((HERE / Path(program).parent / "source_provenance.json").read_bytes())
        records.append(record)
    assert records[0]["analytic_all_momentum_current_nonvanishing_proved"] is True
    assert records[0]["every_equal_momentum_physical_state_sector_retained"] is True
    assert records[0]["strict_derivative_gram_in_every_momentum_claimed"] is False
    assert records[0]["actual_c2_relative_thermal_boundary_bound_certified"] is False
    assert records[1]["sharp_original_endpoint_comparison_proved"] is True
    assert records[1]["physical_principal_source_test_at_every_momentum_proved"] is True
    assert records[1]["complete_source_density_and_cubic_contacts_retained"] is True
    assert records[1]["actual_integrated_thermal_boundary_current_bound_certified"] is False
    assert records[1]["physical_current_margin_certified"] is False
    assert records[1]["original_admissible_small_ratio_family_certified"] is False
    assert records[2]["physical_current_margin_certified"] is False
    assert records[2]["physical_determinant_margin_certified"] is False
    assert records[2]["physical_integrated_origin_exclusion_certified"] is False
    assert records[2]["physical_numerator_endpoints_established"] is False
    assert records[2]["original_admissible_small_ratio_family_certified"] is False
    return sum(method_groups(record) for record in records)


def check_acceptance():
    decision = read_json(HERE / "acceptance/acceptance_decision.json")
    assert decision["input_commit"] == INPUT and decision["input_tree"] == TREE
    assert decision["reviewed_score"] == "1011/25"
    assert decision["new_completion_credit"] == 0
    assert decision["primary_scientific_method_groups"] == 3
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
        if relative.startswith(("signed/", "comparison/")):
            assert record == read_json(HERE / receipt)
        if relative.startswith("momentum/"):
            assert record["original_periods_checked"] == [36, 39]
            assert record["original_inputs_checked"] == 6
            assert record["actual_c2_relative_thermal_boundary_bound_certified"] is False
        result.append({"program": relative, "primary_groups": groups,
                       "exit_code": completed.returncode, "stdout_sha256": digest(completed.stdout.encode())})
    for relative in REVIEW_PROGRAMS:
        completed = subprocess.run([sys.executable, "-I", "-B", str(HERE / relative)],
                                   cwd=REPOSITORY, text=True, capture_output=True,
                                   check=True, timeout=180)
        record = json.loads(completed.stdout)
        assert record.get("passed", record.get("status") == "passed")
        assert record.get("additional_primary_groups", 0) == 0
        if relative == "reviews/verify_root_momentum_review.py":
            assert record == read_json(HERE / "reviews/root_momentum_review_replay.json")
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
    assert groups == 3
    replays = replay() if args.replay else []
    assert check_manifest() == manifest
    assert check_original_sources() == source_result
    assert check_reviews() == review_bindings
    assert check_receipts() == groups
    assert check_acceptance() == acceptance_bindings
    print(json.dumps({
        "passed": True, "input_commit": INPUT, "input_tree": TREE,
        "frozen_packet_files": len(manifest["files"]), **source_result,
        "distinct_component_reviews": len(REVIEWS), "review_bindings": review_bindings,
        "acceptance_bindings": acceptance_bindings,
        "primary_scientific_method_groups": groups,
        "replayed_primary_method_groups": sum(row["primary_groups"] for row in replays),
        "replays": replays, "all_replays_read_only": True,
        "analytic_all_momentum_current_nonvanishing_certified": True,
        "physical_current_margin_certified": False,
        "physical_origin_exclusion_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_tuning_certified": False,
        "reviewed_score": "1011/25=40.44", "new_completion_credit": 0,
        "direct_ward_and_ledger_unchanged": True,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
