#!/usr/bin/env python3
"""Read-only byte, provenance and exact finite replay gate."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[4]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def checkout_revision(root, required):
    result = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=False,
    )
    if result.returncode:
        if required:
            raise RuntimeError("Missing required Git checkout: " + str(root))
        return None
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--external-input-root", required=True, type=Path)
    parser.add_argument("--require-checkouts", action="store_true")
    args = parser.parse_args()
    external = args.external_input_root.resolve()
    manifest = json.loads((PACKET / "verification_manifest.json").read_text())
    provenance = json.loads((PACKET / "input_provenance.json").read_text())

    expected = {item["path"] for item in manifest["files"]}
    actual = {
        path.relative_to(PACKET).as_posix()
        for path in PACKET.rglob("*")
        if path.is_file() and path.name != "verification_manifest.json"
    }
    assert actual == expected, ("packet file set", sorted(actual ^ expected))
    for item in manifest["files"]:
        data = (PACKET / item["path"]).read_bytes()
        assert len(data) == item["bytes"], item["path"]
        assert digest(data) == item["sha256"], item["path"]
    workflow = manifest["workflow"]
    data = (ROOT / workflow["path"]).read_bytes()
    assert len(data) == workflow["bytes"], workflow["path"]
    assert digest(data) == workflow["sha256"], workflow["path"]

    for item in provenance["sources"]:
        source_root = ROOT if item["root"] == "repository" else external
        data = (source_root / item["path"]).read_bytes()
        assert len(data) == item["bytes"], item["path"]
        assert git_blob(data) == item["git_blob"], item["path"]

    head = checkout_revision(ROOT, args.require_checkouts)
    auxiliary_head = checkout_revision(external, args.require_checkouts)
    if auxiliary_head is not None:
        assert auxiliary_head == provenance["external_input_commit"]

    replays = []
    for item in manifest["programs"]:
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(PACKET / item["path"])],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        if result.returncode:
            raise RuntimeError(item["path"] + "\n" + result.stdout + result.stderr)
        report = json.loads(result.stdout)
        receipt = json.loads((PACKET / item["receipt"]).read_text())
        if "receipt_key" in item:
            assert receipt["exit_code"] == 0, item["receipt"]
            assert receipt["verifier_sha256"] == digest((PACKET / item["path"]).read_bytes())
            receipt = receipt[item["receipt_key"]]
        assert report == receipt, ("receipt replay", item["path"])
        assert report[item["group_field"]] == item["exact_groups"], item["path"]
        replays.append({"program": item["path"], "exact_groups": item["exact_groups"], "result": report})

    # Every replay is read-only; verify the complete frozen packet a second time.
    for item in manifest["files"]:
        assert digest((PACKET / item["path"]).read_bytes()) == item["sha256"], item["path"]
    print(json.dumps({
        "status": "passed",
        "output_checkout": head,
        "input_commit": provenance["input_commit"],
        "external_input_commit": provenance["external_input_commit"],
        "frozen_files": len(expected),
        "byte_exact_input_sources": len(provenance["sources"]),
        "exact_groups": sum(item["exact_groups"] for item in manifest["programs"]),
        "replays": replays,
        "reviewed_score": "1011/25",
        "new_completion_credit": 0,
        "physical_haar_integral_evaluated": False,
        "physical_endpoint_sign_established": False,
        "admissible_residual_sequence_established": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
