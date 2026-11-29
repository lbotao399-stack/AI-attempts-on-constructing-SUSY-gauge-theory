#!/usr/bin/env python3
"""Verify frozen bytes and replay scoped algebra; no analytic certification."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "verification_manifest.json").read_text())
    assert manifest["input_commit"] == "926790a20b0a4c34694dc5d56a027a00891b66a7"
    assert manifest["accepted_increment"] == "0"
    assert manifest["reviewed_score"] == "1011/25 = 40.44"
    expected = manifest["files"]
    actual = {
        path.relative_to(root).as_posix()
        for path in root.rglob("*")
        if path.is_file() and path.name != "verification_manifest.json"
    }
    assert actual == set(expected), {"missing": sorted(set(expected) - actual),
                                    "unexpected": sorted(actual - set(expected))}
    for name, receipt in expected.items():
        data = (root / name).read_bytes()
        assert len(data) == receipt["bytes"], name
        assert hashlib.sha256(data).hexdigest() == receipt["sha256"], name
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert blob == receipt["git_blob"], name

    provenance = json.loads((root / "input_provenance.json").read_text())
    assert provenance["input_commit"] == manifest["input_commit"]
    assert provenance["input_tree"] == "fbcc0e1e94120ec773db2b34e3e9647bd78dabee"
    source_copies = 0
    for directory in ("acceptance", "existence"):
        registry = json.loads((root / directory / "source_registry.json").read_text())
        assert registry["input_commit"] == manifest["input_commit"]
        for source in registry["sources"]:
            data = (root / directory / source["local_path"]).read_bytes()
            assert len(data) == source["bytes"]
            assert hashlib.sha256(data).hexdigest() == source["sha256"]
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            assert blob == source["git_blob"]
            assert blob == provenance["source_blobs"][source["repository_path"]]
            source_copies += 1

    if args.replay:
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(root / "existence" / "verify_coexistence_controls.py")],
            cwd=root, check=True, capture_output=True, text=True,
        )
        replay = json.loads(result.stdout)
        recorded = json.loads((root / "existence" / "algebraic_scope_controls.json").read_text())
        assert replay == recorded
        assert replay["passed"] and replay["exact_control_groups"] == 3
        assert replay["physical_endpoint_integrals_evaluated"] == 0
        assert replay["claimed_score_increment"] == "0"

    print(json.dumps({
        "passed": True,
        "frozen_files": len(expected),
        "exact_source_copies": source_copies,
        "replayed_exact_control_groups": 3 if args.replay else 0,
        "physical_endpoint_integrals_evaluated": 0,
        "accepted_increment": "0",
        "reviewed_score": "1011/25 = 40.44",
        "analytic_proof_certified_by_program": False,
    }, indent=2))


if __name__ == "__main__":
    main()
