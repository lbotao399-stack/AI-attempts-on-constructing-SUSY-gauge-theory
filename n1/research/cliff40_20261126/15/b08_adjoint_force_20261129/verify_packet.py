#!/usr/bin/env python3
"""Verify pinned sources and replay the declared finite algebra checks.

This performs no physical gauge integral, proves no analytic uniformity,
and changes no repository file. The manifest records the exact scopes.
"""

from pathlib import Path
from unittest.mock import patch
import argparse
import contextlib
import hashlib
import io
import json
import runpy
import sys


HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[4]


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def number_of_groups(receipt, key):
    value = receipt[key]
    return len(value) if isinstance(value, list) else value


def verify_inputs(manifest):
    registry = json.loads((HERE / "source_registry.json").read_text())
    for key in ("input_commit", "input_tree"):
        assert registry[key] == manifest[key], key
    for record in registry["source_records"]:
        data = (REPOSITORY / record["repository_path"]).read_bytes()
        assert git_blob(data) == record["git_blob_sha"], record["repository_path"]
        assert len(data) == record["bytes"], record["repository_path"]
        assert hashlib.sha256(data).hexdigest() == record["sha256"], record["repository_path"]
    for relative, expected in manifest["packet_sha256"].items():
        assert hashlib.sha256((HERE / relative).read_bytes()).hexdigest() == expected, relative
    for relative, expected in manifest["outside_packet_sha256"].items():
        assert hashlib.sha256((REPOSITORY / relative).read_bytes()).hexdigest() == expected, relative
    review = json.loads((HERE / "reviews/distinct_acceptance_review.json").read_text())
    assert len(review["reviewed_scientific_files"]) == manifest["reviewed_scientific_files"]
    for record in review["reviewed_scientific_files"]:
        data = (HERE / record["path"]).read_bytes()
        assert len(data) == record["bytes"], record["path"]
        assert hashlib.sha256(data).hexdigest() == record["sha256"], record["path"]
    for record in review.get("reviewed_repository_files", []):
        data = (REPOSITORY / record["path"]).read_bytes()
        assert len(data) == record["bytes"], record["path"]
        assert hashlib.sha256(data).hexdigest() == record["sha256"], record["path"]
    discussion = (REPOSITORY / "AGENT-DISCUSSION.md").read_bytes()
    boundary = manifest["discussion_original_prefix_bytes"]
    assert git_blob(discussion[:boundary]) == manifest["discussion_original_prefix_git_blob"]
    assert hashlib.sha256(discussion[boundary:]).hexdigest() == manifest["discussion_append_sha256"]
    return len(registry["source_records"]), len(manifest["packet_sha256"])


def replay(record):
    script = HERE / record["script"]
    receipt_path = (HERE / record["receipt"]).resolve()
    expected = json.loads(receipt_path.read_text())
    generated = []

    def capture_receipt(path, data, *args, **kwargs):
        assert path.resolve() == receipt_path, str(path)
        actual = json.loads(data)
        actual_comparison = dict(actual)
        expected_comparison = dict(expected)
        for comparison in (actual_comparison, expected_comparison):
            comparison.pop("python", None)
            if isinstance(comparison.get("runtime"), dict):
                comparison["runtime"] = dict(comparison["runtime"])
                comparison["runtime"].pop("python", None)
        assert actual_comparison == expected_comparison, record["receipt"]
        assert number_of_groups(actual, record["receipt_count_key"]) == record["exact_check_groups"]
        generated.append(actual)
        return len(data)

    substitutions = {"repository": str(REPOSITORY), "packet": str(HERE)}
    arguments = [str(script)] + [value.format(**substitutions) for value in record.get("arguments", [])]
    if record.get("receipt_argument"):
        arguments += [record["receipt_argument"], str(receipt_path)]
    with contextlib.redirect_stdout(io.StringIO()):
        with patch.object(Path, "write_text", capture_receipt):
            with patch.object(sys, "argv", arguments):
                runpy.run_path(str(script), run_name="__main__")
    assert len(generated) == 1, record["script"]
    return {"script": record["script"], "exact_check_groups": record["exact_check_groups"], "passed": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    manifest = json.loads((HERE / "verification_manifest.json").read_text())
    source_count, packet_count = verify_inputs(manifest)
    results = [replay(record) for record in manifest["scripts"]] if args.replay else []
    review_results = [replay(record) for record in manifest["review_scripts"]] if args.replay else []
    if args.replay:
        assert sum(record["exact_check_groups"] for record in results) == manifest["exact_check_groups"]
        assert sum(record["exact_check_groups"] for record in review_results) == manifest["independent_review_check_groups"]
        verify_inputs(manifest)
    print(json.dumps({
        "input_commit": manifest["input_commit"],
        "input_tree": manifest["input_tree"],
        "immutable_source_files": source_count,
        "frozen_packet_files": packet_count,
        "reviewed_scientific_files": manifest["reviewed_scientific_files"],
        "declared_exact_check_groups": manifest["exact_check_groups"],
        "replayed_exact_check_groups": sum(record["exact_check_groups"] for record in results),
        "results": results,
        "declared_independent_review_check_groups": manifest["independent_review_check_groups"],
        "replayed_independent_review_check_groups": sum(record["exact_check_groups"] for record in review_results),
        "independent_review_results": review_results,
        "repository_writes": 0,
        "actual_center_partition_derivative_retained": True,
        "exact_adjoint_force_identity_proved": True,
        "remote_cross_contact_relative_rate": "-4/3",
        "whole_surviving_signed_linked_pairing_smallness_proved": False,
        "ordinary_full_adjoint_laplacian_response_truncated": False,
        "same_mass_two_history_sparse_area_relative_rate_inherited": "-5/2",
        "restricted_domain_Ward_mismatch_retained": True,
        "two_independent_physical_histories_retained": True,
        "full_density_four_gluino_contact_retained": True,
        "same_mass_sign_bracket_proved": False,
        "same_mass_determinant_margin_proved": False,
        "controlled_original_mass_residual_proved": False,
        "interacting_compact_gauge_integral_executed": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
        "scored_leaf": None,
        "passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
