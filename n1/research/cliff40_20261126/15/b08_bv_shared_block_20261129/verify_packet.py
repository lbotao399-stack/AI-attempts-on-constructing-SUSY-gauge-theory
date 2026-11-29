#!/usr/bin/env python3
"""Verify and replay the frozen shared-block scientific method packet.

The analytic proofs establish uniform evaluation-error estimates. These
finite checks do not evaluate the original gauge integral or tune a mass.
"""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
INPUT_COMMIT = "e0af6b5b5d20183686d12ec51de5a99071bc8364"
INPUT_TREE = "d0f4f5656202495ba9080183d5d6707f016ca63e"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_file(name):
    relative = PurePosixPath(name)
    require(not relative.is_absolute() and ".." not in relative.parts,
            "A packet path must stay inside its packet: " + name)
    path = ROOT.joinpath(*relative.parts)
    require(path.resolve().is_relative_to(ROOT), "Path escaped packet: " + name)
    require(path.is_file(), "Missing file: " + name)
    return path


def hashes(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        ).hexdigest(),
    }


def verify_files(manifest):
    declared = {record["path"] for record in manifest["files"]}
    require(len(declared) == len(manifest["files"]), "Duplicate manifest path")
    actual = {path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*")
              if path.is_file() and path.name != "verification_manifest.json"}
    require(actual == declared,
            "Inventory differs: " + repr(sorted(actual.symmetric_difference(declared))))
    for record in manifest["files"]:
        actual_hashes = hashes(local_file(record["path"]).read_bytes())
        for key, value in actual_hashes.items():
            require(value == record[key], "Changed " + key + ": " + record["path"])
    for binding in manifest["review_bindings"]:
        reviewed = local_file(binding["reviewed_file"]).read_bytes()
        require(hashlib.sha256(reviewed).hexdigest() == binding["sha256"],
                "Reviewed file changed: " + binding["reviewed_file"])
        require(binding["sha256"] in local_file(binding["review_file"]).read_text(),
                "Signed review lacks its binding: " + binding["review_file"])


def verify_original_inputs():
    provenance = json.loads(local_file("input_provenance.json").read_text())
    require(provenance["input_commit"] == INPUT_COMMIT, "Wrong provenance commit")
    require(provenance["input_tree"] == INPUT_TREE, "Wrong provenance tree")
    require(provenance["claimed_new_completion_credit"] == "0", "Unproved credit")
    require(provenance["reviewed_score"] == "1011/25", "Changed reviewed score")
    declared = {record["local_file"] for record in provenance["inputs"]}
    actual = {path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*")
              if path.is_file() and "inputs" in path.relative_to(ROOT).parts}
    require(actual == declared, "Input provenance inventory differs")
    for record in provenance["inputs"]:
        for key, value in hashes(local_file(record["local_file"]).read_bytes()).items():
            require(record[key] == value, "Changed original input: " + record["local_file"])
    return len(declared)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(local_file("verification_manifest.json").read_text())
    require(manifest["input_commit"] == INPUT_COMMIT, "Wrong scientific input commit")
    require(manifest["input_tree"] == INPUT_TREE, "Wrong scientific input tree")
    require(manifest["completion_credit_claimed"] == "0", "No increment is proved")
    require(manifest["reviewed_score"] == "1011/25", "Reviewed score is unchanged")
    verify_files(manifest)
    input_count = verify_original_inputs()
    results = []
    method_groups = 0
    for replay in manifest["replays"]:
        expected_bytes = local_file(replay["receipt"]).read_bytes()
        receipt = json.loads(expected_bytes)
        method_groups += receipt[replay["groups_key"]]
        if args.replay:
            completed = subprocess.run(
                [sys.executable, "-I", "-B", str(local_file(replay["script"]))],
                cwd=ROOT, capture_output=True, check=True, timeout=480)
            require(completed.stdout == expected_bytes,
                    "Replay differs from frozen bytes: " + replay["script"])
            require(not completed.stderr, "Unexpected replay stderr: " + replay["script"])
            results.append({"script": replay["script"], "status": "passed"})
    require(method_groups == manifest["scientific_method_groups"], "Group total differs")
    verify_files(manifest)
    print(json.dumps({
        "status": "passed",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "frozen_packet_files_excluding_manifest": len(manifest["files"]),
        "review_bindings_verified": len(manifest["review_bindings"]),
        "original_input_files_verified": input_count,
        "replayed": args.replay,
        "replays": results,
        "scientific_method_groups": method_groups,
        "provenance_checks_are_scientific_groups": False,
        "original_SU2_Wilson_integrals_evaluated": 0,
        "all_N_current_normalized_error_proved_in_analytic_notes": True,
        "physical_signed_center_evaluated": False,
        "physical_response_determinant_exclusion": False,
        "tuned_family_proved": False,
        "finite_QME_closure_claimed": False,
        "speedup_claimed": False,
        "completion_credit_claimed": "0",
        "reviewed_score": "1011/25",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
