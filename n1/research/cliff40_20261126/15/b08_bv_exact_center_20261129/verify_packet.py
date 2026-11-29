#!/usr/bin/env python3
"""Verify immutable packet bytes and replay only its declared exact method groups."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
INPUT = "478dbb65198ba7f5591d2a1bdc145ffc59a0edd2"
TREE = "e19673011b58c934154ebd713d8f0a713e9b9059"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def verify_bytes(manifest):
    assert manifest["input_commit"] == INPUT
    assert manifest["input_tree"] == TREE
    assert manifest["scientific_method_groups"] == 18
    assert manifest["reviewed_score"] == "1011/25"
    assert manifest["completion_credit_claimed"] == "0"
    expected = {row["path"] for row in manifest["files"]}
    actual = {file.relative_to(ROOT).as_posix() for file in ROOT.rglob("*")
              if file.is_file() and "__pycache__" not in file.parts
              and file.name != "verification_manifest.json"}
    assert expected == actual, {"unbound_files": sorted(actual - expected),
                                "missing_files": sorted(expected - actual)}
    for row in manifest["files"]:
        data = (ROOT / row["path"]).read_bytes()
        assert len(data) == row["bytes"], row["path"]
        assert digest(data) == row["sha256"], row["path"]
        assert git_blob(data) == row["git_blob"], row["path"]
    acceptance = json.loads((ROOT / "acceptance/acceptance_decision.json").read_text())
    for row in acceptance["reviewed_files"]:
        assert digest((ROOT / row["path"]).read_bytes()) == row["sha256"], row["path"]
    for row in manifest["analytic_review_bindings"]:
        review = (ROOT / row["review_file"]).read_text()
        assert row["sha256"] in review, row["review_file"]
        assert digest((ROOT / row["reviewed_file"]).read_bytes()) == row["sha256"], row["reviewed_file"]
    sources = json.loads((ROOT / "input_provenance.json").read_text())
    assert sources["input_commit"] == INPUT and sources["input_tree"] == TREE
    for row in sources["sources"]:
        data = (ROOT / row["local_path"]).read_bytes()
        assert digest(data) == row["sha256"] and git_blob(data) == row["git_blob"]
    original_files_checked = 0
    for ancestor in ROOT.parents:
        if (ancestor / "n1/research/cliff40_20261126/15").is_dir():
            for row in sources["sources"]:
                data = (ancestor / row["repository_path"]).read_bytes()
                assert digest(data) == row["sha256"] and git_blob(data) == row["git_blob"]
                original_files_checked += 1
            break
    return {"bound_packet_files": len(expected),
            "acceptance_hash_bindings": len(acceptance["reviewed_files"]),
            "distinct_analytic_review_bindings": len(manifest["analytic_review_bindings"]),
            "bound_original_input_copies": len(sources["sources"]),
            "original_repository_files_checked": original_files_checked}


def replay(specification):
    process = subprocess.run([sys.executable, "-I", "-B", str(ROOT / specification["script"])],
                             cwd=ROOT, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, check=False)
    if process.returncode:
        raise AssertionError({"script": specification["script"],
                              "stdout_tail": process.stdout[-4000:],
                              "stderr_tail": process.stderr[-4000:]})
    result = json.loads(process.stdout)
    assert result[specification["count_key"]] == specification["groups"]
    certificate = json.loads((ROOT / specification["certificate"]).read_text())
    if specification.get("stdout_is_full_certificate", True):
        assert result == certificate, specification["script"]
    return {"script": specification["script"], "groups_passed": specification["groups"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    arguments = parser.parse_args()
    manifest = json.loads((ROOT / "verification_manifest.json").read_text())
    receipt = {"status": "passed", "input_commit": INPUT,
               "provenance_groups_passed": 2,
               "provenance": verify_bytes(manifest),
               "original_physical_centers_evaluated": 0,
               "tuned_family_constructed": False,
               "completion_credit": "0", "reviewed_score": "1011/25"}
    if arguments.replay:
        with ThreadPoolExecutor(max_workers=2) as executor:
            receipt["scientific_replays"] = list(executor.map(replay, manifest["replays"]))
        receipt["scientific_method_groups_passed"] = sum(
            row["groups_passed"] for row in receipt["scientific_replays"])
        assert receipt["scientific_method_groups_passed"] == 18
        # All primary checkers are read-only by default.  Verify their frozen
        # files again to catch an unintended mutation during the replay.
        assert receipt["provenance"] == verify_bytes(manifest)
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
