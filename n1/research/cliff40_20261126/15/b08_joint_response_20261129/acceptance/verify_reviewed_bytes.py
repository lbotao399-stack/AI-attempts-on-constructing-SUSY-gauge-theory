#!/usr/bin/env python3
"""Read-only review-byte and receipt checks; no scientific groups are rerun."""

import hashlib
import json
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parent.parent
INPUT_COMMIT = "3734fd7bf60dbc9dc1726117697a5f45b7d5882e"
INPUT_TREE = "5c81c9901a8c01cd089e402efe9a649f49f95eae"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_file(name):
    relative = PurePosixPath(name)
    require(not relative.is_absolute() and ".." not in relative.parts,
            "Invalid packet-relative review path: " + name)
    path = ROOT.joinpath(*relative.parts)
    require(path.resolve().is_relative_to(ROOT) and path.is_file(),
            "Missing or escaped reviewed file: " + name)
    return path


def read_json(name):
    return json.loads(local_file(name).read_text())


def main():
    unique_files = set()
    byte_checks = 0
    for name in (
        "acceptance/kernel_reviewed_bytes.json",
        "acceptance/physical_reviewed_bytes.json",
        "acceptance/summary_reviewed_bytes.json",
        "kernel/physical_reviewed_bytes.json",
    ):
        record = read_json(name)
        require(record["input_commit"] == INPUT_COMMIT,
                "Review refers to a different input: " + name)
        if "input_tree" in record:
            require(record["input_tree"] == INPUT_TREE,
                    "Review refers to a different tree: " + name)
        require(str(record["new_completion_credit"]) == "0",
                "Unexpected completion credit: " + name)
        for entry in record["reviewed_files"]:
            data = local_file(entry["path"]).read_bytes()
            require(len(data) == entry["bytes"],
                    "Changed reviewed byte length: " + entry["path"])
            require(hashlib.sha256(data).hexdigest() == entry["sha256"],
                    "Changed reviewed SHA256: " + entry["path"])
            git_blob = hashlib.sha1(
                b"blob " + str(len(data)).encode("ascii") + b"\0" + data
            ).hexdigest()
            require(git_blob == entry["git_blob"],
                    "Changed reviewed Git blob: " + entry["path"])
            unique_files.add(entry["path"])
            byte_checks += 1

    cross_review = read_json("physical/independent_kernel_review.json")
    require(cross_review["input_commit"] == INPUT_COMMIT
            and cross_review["input_tree"] == INPUT_TREE,
            "Cross-review refers to a different input")
    require(cross_review["completion_credit_claimed"] == 0,
            "Cross-review claims completion credit")
    for name, expected in cross_review["reviewed_sha256"].items():
        require(hashlib.sha256(local_file(name).read_bytes()).hexdigest() == expected,
                "Cross-review SHA256 mismatch: " + name)
        unique_files.add(name)
        byte_checks += 1

    for replay, author_receipt in (
        ("acceptance/kernel_independent_replay.json", "kernel/joint_temporal_kernel_checks.json"),
        ("acceptance/physical_independent_replay.json", "physical/verification_result.json"),
        ("kernel/physical_independent_replay.json", "physical/verification_result.json"),
    ):
        require(local_file(replay).read_bytes() == local_file(author_receipt).read_bytes(),
                "Independent receipt differs: " + replay)

    kernel_result = read_json("kernel/joint_temporal_kernel_checks.json")
    physical_result = read_json("physical/verification_result.json")
    require(kernel_result["scientific_group_count"] == 5
            and physical_result["exact_method_group_count"] == 4,
            "The two author group counts have changed")
    decision = read_json("acceptance/acceptance_decision.json")
    require(decision["input_commit"] == INPUT_COMMIT
            and decision["input_tree"] == INPUT_TREE,
            "Acceptance decision has a different input")
    require(decision["reviewed_score"] == "1011/25"
            and decision["new_completion_credit"] == "0",
            "The unchanged acceptance decision has changed")
    require(decision["auxiliary_method_group_count"] == 9,
            "Method groups were recounted")
    require(decision["original_SU2_Wilson_integrals_evaluated"] == 0,
            "An unevaluated physical integral was claimed")

    print(json.dumps({
        "status": "passed",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "distinct_analytic_review_records": 4,
        "review_binding_records_including_summary": 5,
        "frozen_reviewed_files": len(unique_files),
        "review_byte_checks": byte_checks,
        "independent_receipt_byte_matches": 3,
        "scientific_groups_replayed_by_this_program": 0,
        "byte_checks_are_scientific_groups": False,
        "new_completion_credit": "0",
        "reviewed_score": "1011/25",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
