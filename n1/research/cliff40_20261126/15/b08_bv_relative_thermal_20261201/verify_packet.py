#!/usr/bin/env python3
"""Read-only complete midpoint and joint coefficient verification gate."""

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


def check_frozen_files(manifest):
    expected = {item["path"] for item in manifest["files"]}
    assert len(expected) == len(manifest["files"]), "duplicate manifest paths"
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
    return len(expected)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--external-input-root", required=True, type=Path)
    parser.add_argument("--require-checkouts", action="store_true")
    args = parser.parse_args()
    external = args.external_input_root.resolve()
    manifest = json.loads((PACKET / "verification_manifest.json").read_text())
    provenance = json.loads((PACKET / "input_provenance.json").read_text())
    frozen_count = check_frozen_files(manifest)

    for item in provenance["sources"]:
        assert item["root"] in ("repository", "external_input")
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
            cwd=ROOT, capture_output=True, check=False,
        )
        if result.returncode:
            raise RuntimeError(item["path"] + "\n" + (result.stdout + result.stderr).decode())
        receipt_bytes = (PACKET / item["receipt"]).read_bytes()
        assert result.stdout == receipt_bytes, ("byte-exact receipt replay", item["path"])
        report = json.loads(result.stdout)
        assert report["result"]["status"] == "passed"
        assert report["verifier_sha256"] == digest((PACKET / item["path"]).read_bytes())
        groups = report
        for key in item["group_path"]:
            groups = groups[key]
        assert groups == item["exact_groups"], item["path"]
        replays.append({"program": item["path"], "exact_groups": groups, "result": report})

    assert check_frozen_files(manifest) == frozen_count
    print(json.dumps({
        "status": "passed",
        "output_checkout": head,
        "input_commit": provenance["input_commit"],
        "external_input_commit": provenance["external_input_commit"],
        "frozen_files": frozen_count,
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
