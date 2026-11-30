#!/usr/bin/env python3
"""Read-only frozen gate for the complete marked-signal PR232 continuation.

Six primary exact method groups.  Local actual-current bounds and a
conditional obstruction do not certify the complete physical margin,
electric origin, numerator endpoints, or admissible mass sequence.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[4]
INPUT = "836b6f54e8a21c5478d0f681924a3e88bb29420b"
TREE = "ed039a5f4a882427ef795901318e3c2a57ae36ca"
WORKFLOW = ".github/workflows/b08-bv-marked-signal-20261129.yml"
PRIMARY = (
    ("contraction/verify_complete_marked_source_amplitudes.py", 2),
    ("normalization/verify_complete_current_character_remainder.py", 1),
    ("boundary/verify_actual_current_two_boundary_bound.py", 1),
    ("separator/verify_complete_pulse_current_comparison.py", 2),
)
REVIEWS = (
    "reviews/signed_review_marked_amplitudes.json",
    "reviews/root_normalization_review.json",
    "review_boundary/boundary_review.json",
    "review_separator/separator_review.json",
)
REVIEW_PROGRAMS = (
    "review_boundary/verify_boundary_review.py",
    "review_separator/verify_separator_review.py",
)


def read_json(path):
    return json.loads(path.read_text())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def packet_paths():
    return {path.relative_to(HERE).as_posix() for path in HERE.rglob("*")
            if path.is_file() and "__pycache__" not in path.parts
            and path.suffix != ".pyc" and path.name != "verification_manifest.json"}


def check_row(path, row):
    data = path.read_bytes()
    assert digest(data) == row["sha256"], str(path)
    if "bytes" in row:
        assert len(data) == row["bytes"], str(path)
    if "git_blob" in row:
        assert git_blob(data) == row["git_blob"], str(path)
    return data


def verify_packet_rows(rows):
    assert len({row["path"] for row in rows}) == len(rows)
    assert packet_paths() == {row["path"] for row in rows}
    for row in rows:
        check_row(HERE / row["path"], row)


def verify_original_inputs():
    source = read_json(HERE / "input_provenance.json")
    assert source["input_commit"] == INPUT and source["input_tree"] == TREE
    copies, inherited = source["source_copies"], source["inherited_repository_inputs"]
    assert len(copies) == 10 and len(inherited) == 13
    paths, blobs = set(), set()
    for row in copies + inherited:
        raw = check_row(REPOSITORY / row["repository_path"], row)
        if "copy" in row:
            assert raw == (HERE / row["copy"]).read_bytes(), row["copy"]
        paths.add(row["repository_path"])
        blobs.add(row["git_blob"])
    assert len(paths) == source["original_source_paths"] == 18
    assert len(blobs) == source["unique_original_source_blobs"] == 15
    protected = source["protected_original_files"]
    assert len(protected) == 3
    assert {row["path"]: row["git_blob"] for row in protected} == {
        "n1/milestones/ledger.json": "907edb7ca9bf348b5ca547bb87503470527a657d",
        "n1/milestones/B08_refinement_1_5.md": "1628fa0e681cff975e6491bd3547c0bd7790a360",
        "coordination/assessment.json": "378c320d152b09b8a3c6e5e20277fe6c76e2510b",
    }
    for row in protected:
        check_row(REPOSITORY / row["path"], row)
    return {"source_copies": len(copies), "inherited_repository_inputs": len(inherited),
            "original_source_paths": len(paths), "unique_original_source_blobs": len(blobs),
            "protected_original_files": len(protected)}


def verify_reviews():
    count = 0
    for relative in REVIEWS:
        path = HERE / relative
        record = read_json(path)
        assert record["input_commit"] == INPUT
        assert record.get("input_tree", TREE) == TREE
        assert record["new_completion_credit"] == 0
        assert record["additional_primary_groups"] == 0
        author = record.get("reviewed_author", record.get("author_reviewed"))
        assert author and author != record["reviewer"], relative
        bindings = record["bindings"]
        assert len(bindings) >= 4
        for row in bindings:
            target = REPOSITORY / row["repository_path"] if "repository_path" in row else HERE / row["path"]
            check_row(target, row)
            count += 1
        if "review_document_sha256" in record:
            assert digest(path.with_suffix(".md").read_bytes()) == record["review_document_sha256"]
        if "review_verifier_sha256" in record:
            program = "verify_boundary_review.py" if "boundary" in relative else "verify_separator_review.py"
            assert digest((path.parent / program).read_bytes()) == record["review_verifier_sha256"]
    return count


def verify_receipts():
    contraction = read_json(HERE / "contraction/complete_marked_source_amplitudes_receipt.json")
    normalization = read_json(HERE / "normalization/complete_current_character_remainder_receipt.json")
    boundary = read_json(HERE / "boundary/actual_current_two_boundary_bound_receipt.json")
    separator = read_json(HERE / "separator/complete_pulse_current_comparison_receipt.json")
    assert contraction["primary_exact_method_groups"] == 2
    assert normalization["primary_scientific_method_groups"] == 1
    assert boundary["primary_exact_method_groups"] == 1
    separator_counts = [separator[key] for key in (
        "primary_exact_method_groups", "primary_scientific_method_groups", "primary_method_groups") if key in separator]
    assert separator_counts and all(value == 2 for value in separator_counts)
    assert boundary["actual_c2_local_boundary_bound_certified"] is True
    assert boundary["complete_marked_error_relative_bound_certified"] is False
    assert normalization["actual_current_divisor_preserved"] is True
    assert normalization["complete_character_center_margin_certified"] is False
    assert contraction["actual_c2_normalization_replaced"] is False
    for record in (contraction, normalization, boundary, separator):
        assert record["input_commit"] == INPUT
        assert int(record.get("new_completion_credit", record.get("completion_credit"))) == 0
    return {"complete_marked_amplitudes": 2, "actual_current_one_link_remainder": 1,
            "both_electric_boundaries": 1, "original_pulse_conditional_comparison": 2}


def verify_acceptance():
    decision = read_json(HERE / "acceptance/acceptance_decision.json")
    assert decision["input_commit"] == INPUT and decision["input_tree"] == TREE
    assert decision["reviewed_score"] == "1011/25"
    assert decision["new_completion_credit"] == 0
    assert decision["primary_scientific_method_groups"] == 6
    for key in ("physical_current_margin_certified", "physical_origin_exclusion_certified",
                "physical_numerator_endpoints_established", "physical_tuning_certified"):
        assert decision[key] is False, key
    for row in decision["bindings"]:
        path = REPOSITORY / row["repository_path"] if "repository_path" in row else HERE / row["path"]
        check_row(path, row)
    canonical = read_json(HERE / "acceptance/canonical_input_audit.json")
    assert canonical["input_commit"] == INPUT and canonical["input_tree"] == TREE
    assert canonical["atomic_leaves"] == 86
    assert canonical["route_totals"] == {
        "native_original": "25", "native_corners": "26", "wilson_majorana": "1011/25"}
    assert canonical["input_copies_checked"] == 10
    assert canonical["inherited_repository_inputs_checked"] == 13
    assert canonical["distinct_input_paths"] == 18 and canonical["distinct_input_blobs"] == 15
    assert canonical["criteria_changed"] is False and canonical["ledger_changed"] is False
    assert canonical["direct_ward_changed"] is False
    original = read_json(HERE / "input_provenance.json")
    declared = {(row["repository_path"], row["sha256"], row.get("copy"))
                for row in original["source_copies"] + original["inherited_repository_inputs"]}
    audited = {(row["repository_path"], row["sha256"], row.get("copied_path"))
               for row in canonical["inputs"]}
    assert declared == audited
    return len(decision["bindings"])


def run_program(relative):
    result = subprocess.run([sys.executable, "-I", "-B", str(HERE / relative)],
                            cwd=REPOSITORY, text=True, capture_output=True, check=False)
    if result.returncode:
        raise RuntimeError(relative + " failed\n" + result.stdout + "\n" + result.stderr)
    parsed = json.loads(result.stdout)
    assert parsed.get("passed") is True or parsed.get("status") == "passed", relative
    return parsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    manifest = read_json(HERE / "verification_manifest.json")
    assert manifest["input_commit"] == INPUT and manifest["input_tree"] == TREE
    assert manifest["reviewed_score"] == "1011/25" and manifest["new_completion_credit"] == 0
    rows = manifest["files"]
    verify_packet_rows(rows)
    assert digest((REPOSITORY / WORKFLOW).read_bytes()) == manifest["workflow_sha256"]
    originals = verify_original_inputs()
    reviews = verify_reviews()
    groups = verify_receipts()
    acceptance = verify_acceptance()
    primary, independent = [], []
    if args.replay:
        assert importlib.metadata.version("sympy") == "1.14.0"
        assert importlib.metadata.version("mpmath") == "1.3.0"
        for relative, count in PRIMARY:
            run_program(relative)
            primary.append({"program": relative, "primary_method_groups": count, "passed": True})
        for relative in REVIEW_PROGRAMS:
            run_program(relative)
            independent.append({"program": relative, "additional_primary_groups": 0, "passed": True})
        verify_packet_rows(rows)
        verify_original_inputs()
        assert digest((REPOSITORY / WORKFLOW).read_bytes()) == manifest["workflow_sha256"]
    print(json.dumps({
        "status": "passed", "input_commit": INPUT, "input_tree": TREE,
        "bound_packet_files": len(rows), "original_inputs": originals,
        "independent_analytic_hash_bindings": reviews,
        "acceptance_hash_bindings": acceptance,
        "primary_method_groups_by_component": groups,
        "declared_primary_method_groups": 6,
        "replayed_primary_method_groups": sum(row["primary_method_groups"] for row in primary),
        "primary_replays": primary, "independent_review_replays": independent,
        "actual_c2_local_kernel_bound_certified": True,
        "actual_c2_local_boundary_bound_certified": True,
        "strict_marked_covariance_reduction_certified": True,
        "conditional_current_comparison_obstruction_certified": True,
        "physical_current_margin_certified": False,
        "physical_origin_exclusion_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_tuning_certified": False,
        "reviewed_score": "1011/25", "new_completion_credit": 0,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
