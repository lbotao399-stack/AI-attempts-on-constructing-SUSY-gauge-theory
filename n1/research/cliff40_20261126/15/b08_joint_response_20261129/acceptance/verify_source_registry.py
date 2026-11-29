#!/usr/bin/env python3
"""Read-only provenance check; no scientific method group is evaluated."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
registry = json.loads((ROOT / "source_registry.json").read_text())
assert registry["input_commit"] == "3734fd7bf60dbc9dc1726117697a5f45b7d5882e"
assert registry["input_tree"] == "5c81c9901a8c01cd089e402efe9a649f49f95eae"
assert registry["tree_blobs"] == 3727
assert registry["unchanged_ledger_git_blob"] == "907edb7ca9bf348b5ca547bb87503470527a657d"
assert registry["unchanged_assessment_git_blob"] == "378c320d152b09b8a3c6e5e20277fe6c76e2510b"
assert len(registry["sources"]) == 9
for source in registry["sources"]:
    data = (ROOT / source["local_path"]).read_bytes()
    git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert git_blob == source["git_blob"], source["local_path"]
    assert len(data) == source["bytes"], source["local_path"]
    assert hashlib.sha256(data).hexdigest() == source["sha256"], source["local_path"]
print(json.dumps({
    "input_commit": registry["input_commit"],
    "input_tree": registry["input_tree"],
    "verified_exact_source_copies": len(registry["sources"]),
    "source_checks_are_scientific_groups": False,
    "full_ledger_redownloaded": False,
    "status": "passed",
}, indent=2, sort_keys=True))
