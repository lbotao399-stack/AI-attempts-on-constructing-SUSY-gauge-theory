#!/usr/bin/env python3
"""Read-only replay of the frozen finite Wilson BV/Ward pilot.

The declared checks concern exact finite coefficients and source transport.
They do not compute the original interacting gauge integral or tune a mass.
"""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
INPUT_COMMIT = "cf04f3e55e27f4948e592b68417876e33a29ad59"
INPUT_TREE = "9a43dba02d745ee335ab9bdf45a4da23f3d2e754"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_file(name):
    relative = PurePosixPath(name)
    require(not relative.is_absolute() and ".." not in relative.parts,
            "A packet path must stay inside the packet: " + name)
    path = ROOT.joinpath(*relative.parts)
    require(path.resolve().is_relative_to(ROOT), "Path escaped the packet: " + name)
    require(path.is_file(), "Missing packet file: " + name)
    return path


def verify_files(manifest):
    declared = {record["path"] for record in manifest["files"]}
    require(len(declared) == len(manifest["files"]), "Duplicate manifest paths")
    actual = {path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*")
              if path.is_file() and path.name != "verification_manifest.json"}
    require(actual == declared,
            "Packet inventory differs: " + repr(sorted(actual.symmetric_difference(declared))))
    for record in manifest["files"]:
        data = local_file(record["path"]).read_bytes()
        require(len(data) == record["bytes"], "Changed file length: " + record["path"])
        require(hashlib.sha256(data).hexdigest() == record["sha256"],
                "Changed SHA256: " + record["path"])
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
        require(git_blob == record["git_blob"], "Changed Git blob: " + record["path"])
    for binding in manifest["review_bindings"]:
        data = local_file(binding["reviewed_file"]).read_bytes()
        require(hashlib.sha256(data).hexdigest() == binding["sha256"],
                "Reviewed bytes changed: " + binding["reviewed_file"])
        review = local_file(binding["review_file"]).read_text()
        require(binding["sha256"] in review,
                "The signed review does not contain its declared binding")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(local_file("verification_manifest.json").read_text())
    require(manifest["input_commit"] == INPUT_COMMIT, "Wrong scientific input commit")
    require(manifest["input_tree"] == INPUT_TREE, "Wrong scientific input tree")
    require(manifest["completion_credit_claimed"] == "0", "No completion increment is proved")
    require(manifest["reviewed_score"] == "1011/25", "The reviewed score is unchanged")
    verify_files(manifest)
    provenance = json.loads(local_file("input_provenance.json").read_text())
    require(provenance["input_commit"] == INPUT_COMMIT and provenance["input_tree"] == INPUT_TREE,
            "Provenance and scientific input differ")
    require(provenance["claimed_new_completion_credit"] == "0", "Unproved credit in provenance")

    method_groups = 0
    results = []
    for replay in manifest["replays"]:
        receipt = json.loads(local_file(replay["receipt"]).read_text())
        method_groups += receipt[replay["groups_key"]]
        if args.replay:
            completed = subprocess.run(
                [sys.executable, "-I", "-B", str(local_file(replay["script"]))],
                cwd=ROOT, capture_output=True, text=True, check=True, timeout=480)
            expected_stdout = json.loads(local_file(replay.get("stdout_receipt", replay["receipt"])).read_text())
            require(json.loads(completed.stdout) == expected_stdout,
                    "Replay differs from its frozen receipt: " + replay["script"])
            results.append({"script": replay["script"], "status": "passed"})
    require(method_groups == manifest["scientific_method_groups"],
            "Method group total differs from the declared receipts")
    verify_files(manifest)
    print(json.dumps({
        "status": "passed",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "frozen_packet_files_excluding_manifest": len(manifest["files"]),
        "review_bindings_verified": len(manifest["review_bindings"]),
        "replayed": args.replay,
        "replays": results,
        "scientific_method_groups": method_groups,
        "source_byte_checks_count_as_scientific_groups": False,
        "original_SU2_Wilson_integrals_evaluated": 0,
        "finite_QME_closure_claimed": False,
        "physical_endpoint_or_tuned_family_proved": False,
        "completion_credit_claimed": "0",
        "reviewed_score": "1011/25",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
