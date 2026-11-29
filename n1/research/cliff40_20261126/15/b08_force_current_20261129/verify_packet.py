#!/usr/bin/env python3
"""Replay the declared finite diagnostics and verify immutable inputs.

No physical gauge integral or asymptotic estimate is evaluated. Receipt
writes are intercepted; only an optional Python runtime field may differ.
The verifier performs no repository writes and awards no credit.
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


def verify_inputs(manifest):
    registry = json.loads((HERE / "source_registry.json").read_text())
    assert registry["input_commit"] == manifest["input_commit"]
    assert registry["input_tree"] == manifest["input_tree"]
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
        assert actual[record["receipt_count_key"]] == record["exact_check_groups"]
        generated.append(actual)
        return len(data)

    arguments = [str(script)] + record.get("arguments", [])
    if record.get("receipt_argument"):
        arguments += [record["receipt_argument"], str(receipt_path)]
    with contextlib.redirect_stdout(io.StringIO()):
        with patch.object(Path, "write_text", capture_receipt):
            with patch.object(sys, "argv", arguments):
                runpy.run_path(str(script), run_name="__main__")
    assert len(generated) == 1, record["script"]
    return {"script": record["script"],
            "exact_check_groups": generated[0][record["receipt_count_key"]],
            "passed": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Run the three declared exact diagnostic checkers.")
    args = parser.parse_args()
    manifest = json.loads((HERE / "verification_manifest.json").read_text())
    source_count, packet_count = verify_inputs(manifest)
    results = [replay(record) for record in manifest["scripts"]] if args.replay else []
    if args.replay:
        assert sum(record["exact_check_groups"] for record in results) == manifest["exact_check_groups"]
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
        "repository_writes": 0,
        "balanced_transfer_commutator_inequality": "proved at its stated placement",
        "auxiliary_fixture_is_Wilson_model": False,
        "quadratic_score_replaces_exact_score": False,
        "full_density_four_gluino_contact_retained": True,
        "coupling_response_closes_on_current_signal": False,
        "whole_linked_signed_relative_bound_proved": False,
        "controlled_original_mass_residual_proved": False,
        "physical_relative_bound_disproved": False,
        "interacting_compact_gauge_integral_executed": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
        "scored_leaf": None,
        "passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
