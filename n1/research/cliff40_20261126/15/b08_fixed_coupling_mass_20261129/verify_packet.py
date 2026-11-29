#!/usr/bin/env python3
"""Verify frozen bytes and replay auxiliary controls, not physical integrals."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def identities(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "verification_manifest.json").read_text())
    assert manifest["input_commit"] == "aad702ebd2ead6444967c0ba198f9ce6bb843c8b"
    assert manifest["accepted_increment"] == "0"
    assert manifest["reviewed_score"] == "1011/25 = 40.44"
    expected = manifest["files"]

    def verify_frozen_files():
        actual = {
            path.relative_to(root).as_posix()
            for path in root.rglob("*")
            if path.is_file() and path.name != "verification_manifest.json"
        }
        assert actual == set(expected), {
            "missing": sorted(set(expected) - actual),
            "unexpected": sorted(actual - set(expected)),
        }
        for name, receipt in expected.items():
            assert identities((root / name).read_bytes()) == receipt, name

    verify_frozen_files()
    provenance = json.loads((root / "input_provenance.json").read_text())
    assert provenance["input_commit"] == manifest["input_commit"]
    assert provenance["input_tree"] == "ddc0e29b5661d94b0eaeaf3bdba91ffcc01ec31d"
    assert provenance["input_tree_truncated"] is False
    assert provenance["input_blob_count"] == 3629
    assert provenance["protected_input_blobs"]["n1/milestones/ledger.json"] == (
        "907edb7ca9bf348b5ca547bb87503470527a657d")
    source_copies, distinct_sources = 0, set()
    for directory in ("acceptance", "response"):
        registry = json.loads((root / directory / "source_registry.json").read_text())
        assert registry["input_commit"] == manifest["input_commit"]
        for source in registry["sources"]:
            receipt = identities((root / directory / source["local_path"]).read_bytes())
            assert receipt == {key: source[key] for key in receipt}
            assert receipt["git_blob"] == provenance["source_blobs"][source["repository_path"]]
            distinct_sources.add(source["repository_path"])
            source_copies += 1
    assert source_copies == 8 and len(distinct_sources) == 7

    if args.replay:
        programs = (
            ("verify_fixed_coupling_bounds.py", "fixed_coupling_bounds_checks.json"),
            ("regularity/verify_coefficientwise_review.py",
             "regularity/coefficientwise_review_checks.json"),
            ("acceptance/verify_local_enclosure_guards.py",
             "acceptance/local_enclosure_guard_checks.json"),
        )
        outputs = []
        for program, record in programs:
            recorded = json.loads((root / record).read_text())
            result = subprocess.run(
                [sys.executable, "-I", "-B", str(root / program)],
                cwd=root, check=True, capture_output=True, text=True,
            )
            replay = json.loads(result.stdout)
            assert replay == recorded, program
            assert replay["passed"] is True
            outputs.append(replay)
        assert outputs[0]["exact_algebraic_groups"] == 3
        assert outputs[0]["physical_candidate_verified"] is False
        assert outputs[0]["claimed_score_increment"] == "0"
        assert outputs[1]["exact_review_control_groups"] == 2
        assert outputs[1]["physical_endpoint_integrals_evaluated"] == 0
        assert outputs[1]["claimed_completion_credit"] == "0"
        assert len(outputs[2]["boundary_cases"]) == 19
        assert outputs[2]["count_as_additional_scientific_groups"] is False
        assert outputs[2]["physical_integrals_evaluated"] is False
        assert outputs[2]["physical_candidate_verified"] is False
        assert outputs[2]["score_increment"] == "0"
        verify_frozen_files()

    print(json.dumps({
        "passed": True,
        "frozen_files": len(expected),
        "exact_source_copies": source_copies,
        "distinct_source_paths": len(distinct_sources),
        "replayed_exact_control_groups": 5 if args.replay else 0,
        "replayed_arithmetic_boundary_checks": 19 if args.replay else 0,
        "boundary_checks_counted_as_extra_groups": False,
        "physical_endpoint_integrals_evaluated": 0,
        "physical_candidate_verified": False,
        "accepted_increment": "0",
        "reviewed_score": "1011/25 = 40.44",
        "analytic_proof_certified_by_program": False,
    }, indent=2))


if __name__ == "__main__":
    main()
