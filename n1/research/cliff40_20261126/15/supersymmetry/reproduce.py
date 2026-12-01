#!/usr/bin/env python3
"""Replay the frozen supersymmetry packet; finite checks are not closure."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.parse_args()
    manifest = json.loads((HERE / "verification_manifest.json").read_text())
    for item in manifest["files"]:
        relative = Path(item["path"])
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError("manifest path escapes the packet")
        actual = hashlib.sha256((HERE / relative).read_bytes()).hexdigest()
        if actual != item["sha256"]:
            raise ValueError(f"SHA-256 mismatch: {relative}")
    for command in manifest["replay_commands"]:
        script = HERE / command[0]
        subprocess.run([sys.executable, "-I", "-B", str(script), *command[1:]],
                       cwd=HERE, check=True)
    print(json.dumps({
        "status": "PASS",
        "files_checked": len(manifest["files"]),
        "replay_commands": len(manifest["replay_commands"]),
        "input_main": manifest["input_main"],
        "scope": "exact finite replays and file integrity; analytic proofs remain in notes",
        "full_C15_closure": False,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
