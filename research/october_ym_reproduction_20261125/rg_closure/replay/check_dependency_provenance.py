#!/usr/bin/env python3
"""Check the nine pinned dependency revisions without invoking Lake or builds."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess


def capture(command, cwd=None):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = args.source.resolve()
    manifest_path = source / "lake-manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    manifest = json.loads(manifest_bytes)
    packages = []
    for pin in manifest["packages"]:
        path = source / ".lake/packages" / pin["name"]
        revision = capture(["git", "rev-parse", "HEAD"], path)
        changes = capture(["git", "status", "--porcelain", "--untracked-files=no"], path)
        packages.append({
            "name": pin["name"],
            "expected_revision": pin["rev"],
            "actual_revision": revision,
            "revision_matches": revision == pin["rev"],
            "tracked_changes": bool(changes),
        })
    version = capture([str(args.lean.resolve()), "--version"])
    record = {
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "source": str(source),
        "source_review_pin": "b379615f559643d30b49fb2e05e1efb83d755fc8",
        "original_submission_pin": "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
        "human_operator": "Li Botao",
        "ai_system": "ChatGPT GPT-6 Astra Pro",
        "agent": "replay_recovery",
        "manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "manifest_unchanged_during_check": manifest_bytes == manifest_path.read_bytes(),
        "lean": version,
        "lean_matches_pinned_release": "version 4.32.0," in version and
                                      "8c9756b28d64dab099da31a4c09229a9e6a2ef35" in version,
        "packages": packages,
        "source_or_dependency_files_modified_by_check": False,
        "lake_invoked": False,
        "compiler_build_invoked": False,
        "scope": "Pinned dependency revision and tracked-source cleanliness, plus compiler version. No proof-object validation.",
    }
    record["passed"] = (len(packages) == 9 and record["manifest_unchanged_during_check"] and
                        record["lean_matches_pinned_release"] and
                        all(p["revision_matches"] and not p["tracked_changes"] for p in packages))
    args.output.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"passed": record["passed"], "packages": len(packages),
                      "lean": version, "output": str(args.output)}, indent=2))
    raise SystemExit(0 if record["passed"] else 1)


if __name__ == "__main__":
    main()
