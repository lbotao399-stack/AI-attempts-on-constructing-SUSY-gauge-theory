#!/usr/bin/env python3
"""Replay the three exact certificates without regenerating their contents.

The written proofs supply analytic uniformity. This program checks frozen
file identities and executes only the finite statements declared by the
component verifiers. It performs no Wilson path-integral simulation.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PARENT = "74550a0e38db543b07de0ee34fc4efd85aec0222"
COMMANDS = (
    ("force", "verify_interacting_time_smoothing.py"),
    ("mass", "verify_polar_source_mass_derivatives.py"),
    ("transport", "verify_physical_scale_kernel_comparison.py"),
)


def identify(path):
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest(),
    }


def check_entry(base, entry, path_key="path"):
    path = (base / entry[path_key]).resolve()
    if not path.is_relative_to(ROOT):
        raise AssertionError("Recorded path leaves the packet")
    actual = identify(path)
    for key in ("bytes", "sha256", "git_blob"):
        if key in entry and actual[key] != entry[key]:
            raise AssertionError(f"Identity mismatch: {path.relative_to(ROOT)}: {key}")
    return actual


def integrity():
    manifest = json.loads((ROOT / "manifest.json").read_text())
    if manifest["scientific_parent"] != PARENT:
        raise AssertionError("Wrong scientific parent")
    identities = {}
    for entry in manifest["files"]:
        identities[entry["path"]] = check_entry(ROOT, entry)
    expected = set(identities)
    observed = {
        str(path.relative_to(ROOT))
        for path in ROOT.rglob("*")
        if path.is_file() and path.name != "manifest.json"
    }
    if observed != expected:
        raise AssertionError("Packet file set differs from frozen manifest")

    source_entries = 0
    for component, _ in COMMANDS:
        folder = ROOT / component
        registry = json.loads((folder / "source_registry.json").read_text())
        if isinstance(registry, dict) and registry["scientific_parent"] != PARENT:
            raise AssertionError(f"Wrong source parent: {component}")
        entries = registry if isinstance(registry, list) else registry["sources"]
        for entry in entries:
            source_commit = entry.get("source_commit", entry.get("commit", entry.get("ref")))
            if source_commit != PARENT:
                raise AssertionError(f"Wrong imported commit: {component}")
            check_entry(folder, entry, "local_path" if "local_path" in entry else "file")
            source_entries += 1
        receipt = json.loads((folder / "independent_root_review_receipt.json").read_text())
        if receipt["scientific_parent"] != PARENT:
            raise AssertionError(f"Wrong review parent: {component}")
        for entry in receipt["files"]:
            check_entry(folder, entry)

    snapshots = sorted(ROOT.glob("*/reviews/*_snapshot.json"))
    for path in snapshots:
        snapshot = json.loads(path.read_text())
        entries = snapshot.get("files", snapshot.get("reviewed_root_documents"))
        if entries is None:
            raise AssertionError(f"Unrecognized review snapshot: {path.relative_to(ROOT)}")
        for entry in entries:
            check_entry(ROOT, entry)
        if "review_record" in snapshot:
            check_entry(ROOT, snapshot["review_record"])
    force_snapshot = json.loads(
        (ROOT / "mass/reviews/force_review_snapshot.json").read_text()
    )
    if force_snapshot["existing_replay_receipt_sha256"] != identify(
        ROOT / "force/independent_root_review_receipt.json"
    )["sha256"]:
        raise AssertionError("Force review refers to a different replay receipt")
    print(
        f"Integrity passed: {len(identities)} frozen files, "
        f"{source_entries} imported source entries, {len(snapshots)} review snapshots.",
        flush=True,
    )
    return identities


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--integrity-only",
        action="store_true",
        help="Check file identities only; execute no scientific verifier.",
    )
    args = parser.parse_args()
    before = integrity()
    if args.integrity_only:
        print("No scientific replay executed (--integrity-only).")
        return
    for component, script in COMMANDS:
        print(f"Replaying {component}/{script} --check", flush=True)
        subprocess.run(
            [sys.executable, "-I", "-B", script, "--check"],
            cwd=ROOT / component,
            check=True,
        )
    after = integrity()
    if before != after:
        raise AssertionError("Recorded files changed during replay")
    print("All three finite certificates match; recorded files unchanged; B08 remains open.")


if __name__ == "__main__":
    main()
