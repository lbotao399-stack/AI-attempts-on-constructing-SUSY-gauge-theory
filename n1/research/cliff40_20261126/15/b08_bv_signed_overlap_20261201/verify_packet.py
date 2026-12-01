#!/usr/bin/env python3
"""Read-only byte-bound replay of the complete signed-overlap packet."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[4]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def check_frozen(manifest):
    expected = {item["path"] for item in manifest["files"]}
    actual = {p.relative_to(PACKET).as_posix() for p in PACKET.rglob("*")
              if p.is_file() and p.name != "verification_manifest.json"}
    assert expected == actual, ("packet files", sorted(expected ^ actual))
    assert len(expected) == len(manifest["files"])
    for item in manifest["files"]:
        data = (PACKET / item["path"]).read_bytes()
        assert len(data) == item["bytes"], item["path"]
        assert sha256(data) == item["sha256"], item["path"]
    wf = manifest["workflow"]
    data = (ROOT / wf["path"]).read_bytes()
    assert len(data) == wf["bytes"] and sha256(data) == wf["sha256"]
    return len(expected)


def checkout(root, required):
    run = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                         capture_output=True, text=True, check=False)
    if run.returncode:
        if required:
            raise RuntimeError("Required checkout unavailable: " + str(root))
        return None
    return run.stdout.strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--external-input-root", type=Path, required=True)
    parser.add_argument("--require-checkouts", action="store_true")
    args = parser.parse_args()
    external = args.external_input_root.resolve()
    manifest = json.loads((PACKET / "verification_manifest.json").read_text())
    provenance = json.loads((PACKET / "input_provenance.json").read_text())
    count = check_frozen(manifest)
    for source in provenance["sources"]:
        assert source["root"] in ("repository", "external_input")
        source_root = ROOT if source["root"] == "repository" else external
        data = (source_root / source["path"]).read_bytes()
        assert len(data) == source["bytes"], source["path"]
        assert git_blob(data) == source["git_blob"], source["path"]
    output_head = checkout(ROOT, args.require_checkouts)
    external_head = checkout(external, args.require_checkouts)
    if external_head is not None:
        assert external_head == provenance["external_input_commit"]
    replays = []
    for program in manifest["programs"]:
        run = subprocess.run([sys.executable, "-I", "-B", str(PACKET / program["path"])],
                             cwd=ROOT, capture_output=True, check=False)
        if run.returncode:
            raise RuntimeError(program["path"] + "\n" + (run.stdout + run.stderr).decode())
        assert run.stdout == (PACKET / program["receipt"]).read_bytes(), program["path"]
        result = json.loads(run.stdout)
        value = result
        for key in program["group_path"]:
            value = value[key]
        assert value == program["exact_groups"], program["path"]
        replays.append({"program": program["path"], "exact_groups": value,
                        "receipt_sha256": sha256(run.stdout)})
    assert check_frozen(manifest) == count
    print(json.dumps({
        "status": "passed",
        "input_commit": provenance["input_commit"],
        "output_checkout": output_head,
        "external_input_commit": provenance["external_input_commit"],
        "frozen_files": count,
        "original_input_blobs": len(provenance["sources"]),
        "exact_groups": sum(p["exact_groups"] for p in manifest["programs"]),
        "replays": replays,
        "reviewed_score": "1011/25",
        "new_completion_credit": 0,
        "physical_endpoint_supplier_established": False,
        "admissible_residual_sequence_established": False,
        "physical_haar_integral_evaluated": False
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
