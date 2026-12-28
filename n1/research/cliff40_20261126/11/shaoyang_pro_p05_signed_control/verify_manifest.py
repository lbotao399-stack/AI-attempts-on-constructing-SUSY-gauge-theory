#!/usr/bin/env python3
"""Verify this packet's immutable output hashes; optionally check git inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--check-inputs", action="store_true",
                    help="also require all pinned input git objects locally")
args = parser.parse_args()
packet = Path(__file__).resolve().parent
root = next(p for p in packet.parents if (p / ".git").exists())
manifest = json.loads((packet / "manifest.json").read_text())
for item in manifest["outputs"]:
    path = root / item["path"]
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    assert actual == item["sha256"], (item["path"], actual, item["sha256"])
for review in manifest["review_bindings"]:
    text = (root / review["review"]).read_text()
    for target in review["targets"]:
        assert target["sha256"] in text, (review["review"], target["path"])
if args.check_inputs:
    for item in manifest["inputs"]:
        spec = item["commit"] + ":" + item["path"]
        data = subprocess.check_output(["git", "show", spec], cwd=root)
        assert hashlib.sha256(data).hexdigest() == item["sha256"], spec
        blob = subprocess.check_output(
            ["git", "rev-parse", spec], cwd=root, text=True).strip()
        assert blob == item["git_blob"], spec
print(json.dumps({
    "status": "PASS",
    "output_files": len(manifest["outputs"]),
    "review_bindings": len(manifest["review_bindings"]),
    "input_objects": len(manifest["inputs"]) if args.check_inputs else "not requested",
    "scope": "content integrity only; not independent mathematical certification"
}, indent=2))
