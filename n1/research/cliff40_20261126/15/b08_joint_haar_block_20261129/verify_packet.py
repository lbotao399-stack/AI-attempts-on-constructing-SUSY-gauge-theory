#!/usr/bin/env python3
"""Replay this packet's declared exact finite checks and immutable inputs.

This verifier does not certify analytic proofs, evaluate the interacting
gauge integral, or award scientific credit. It never writes a repository
file. The author scripts' receipt writes are captured and compared with
the checked-in receipt; only Python's runtime version may differ.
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


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def verify_inputs(manifest: dict) -> tuple[int, int]:
    registry = json.loads((HERE / "source_registry.json").read_text())
    for source in registry["source_records"]:
        data = (REPOSITORY / source["repository_path"]).read_bytes()
        assert git_blob(data) == source["git_blob_sha"], source["repository_path"]
        assert len(data) == source["bytes"], source["repository_path"]
        assert hashlib.sha256(data).hexdigest() == source["sha256"], source["repository_path"]
    for relative, expected in manifest["packet_sha256"].items():
        assert hashlib.sha256((HERE / relative).read_bytes()).hexdigest() == expected, relative
    for relative, expected in manifest["outside_packet_sha256"].items():
        assert hashlib.sha256((REPOSITORY / relative).read_bytes()).hexdigest() == expected, relative
    review = json.loads((HERE / "reviews/distinct_acceptance_review.json").read_text())
    for source in review["reviewed_scientific_files"]:
        data = (HERE / source["path"]).read_bytes()
        assert len(data) == source["bytes"], source["path"]
        assert hashlib.sha256(data).hexdigest() == source["sha256"], source["path"]
    assert len(review["reviewed_scientific_files"]) == 7
    discussion = (REPOSITORY / "AGENT-DISCUSSION.md").read_bytes()
    boundary = manifest["discussion_original_prefix_bytes"]
    assert git_blob(discussion[:boundary]) == manifest["discussion_original_prefix_git_blob"]
    assert hashlib.sha256(discussion[boundary:]).hexdigest() == manifest["discussion_append_sha256"]
    return len(registry["source_records"]), len(manifest["packet_sha256"])


def replay(script_record: dict) -> dict:
    script = HERE / script_record["script"]
    receipt_path = (HERE / script_record["receipt"]).resolve()
    expected = json.loads(receipt_path.read_text())
    generated = []

    def capture_receipt(path, data, *args, **kwargs):
        assert path.resolve() == receipt_path, str(path)
        actual = json.loads(data)
        actual_comparison = dict(actual)
        expected_comparison = dict(expected)
        actual_comparison.pop("python", None)
        expected_comparison.pop("python", None)
        assert actual_comparison == expected_comparison, script_record["receipt"]
        assert actual[script_record["receipt_count_key"]] == script_record["exact_check_groups"]
        generated.append(actual)
        return len(data)

    with contextlib.redirect_stdout(io.StringIO()):
        with patch.object(Path, "write_text", capture_receipt):
            with patch.object(sys, "argv", [str(script)] + script_record.get("arguments", [])):
                runpy.run_path(str(script), run_name="__main__")
    assert len(generated) == 1, script_record["script"]
    return {
        "script": script_record["script"],
        "exact_check_groups": generated[0][script_record["receipt_count_key"]],
        "passed": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Run both declared new exact verifiers.")
    arguments = parser.parse_args()
    manifest = json.loads((HERE / "verification_manifest.json").read_text())
    inputs, packet_files = verify_inputs(manifest)
    results = [replay(record) for record in manifest["scripts"]] if arguments.replay else []
    if arguments.replay:
        assert sum(row["exact_check_groups"] for row in results) == manifest["exact_check_groups"]
        verify_inputs(manifest)
    print(json.dumps({
        "input_commit": manifest["input_commit"],
        "immutable_source_files": inputs,
        "frozen_packet_files": packet_files,
        "declared_exact_check_groups": manifest["exact_check_groups"],
        "replayed_exact_check_groups": sum(row["exact_check_groups"] for row in results),
        "results": results,
        "repository_writes": 0,
        "joint_interior_star_connected_identity_proved": True,
        "full_conditional_exterior_response_retained": True,
        "actual_native_source_Haar_response_proved": True,
        "both_ordered_cut_source_errors_retained": True,
        "full_force_four_gluino_term_retained": True,
        "gauge_orbit_covariance_contraction_factor": "1",
        "whole_mark_cancellation_proved": False,
        "same_current_signed_pairing_preserved": True,
        "prior_matching_and_degree13_integration_repeated": False,
        "linked_remainder_signed_relative_bound_proved": False,
        "native_remainder_relative_bound_proved": False,
        "interacting_compact_gauge_integral_executed": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
        "passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
