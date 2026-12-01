#!/usr/bin/env python3
"""Check selected October source identities and declaration anchors.

This checker does not run Lean or prove semantic properties of the derivation.
Run against an unchanged submission root containing SOURCES.sha256:

    python verify_source_registry.py --submission /path/to/submission \
        --original /path/to/original --output source_registry_check.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_manifest(path: Path) -> dict[str, str]:
    result: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, relative = line.split(None, 1)
        relative = relative.lstrip("*")
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid SHA256 entry for {relative}")
        if relative in result and result[relative] != digest:
            raise ValueError(f"Conflicting manifest entries for {relative}")
        result[relative] = digest
    return result


DECLARATION = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*"
    r"(?:def|abbrev|lemma|theorem|structure)\s+(\S+)",
    re.MULTILINE,
)


def verify_tree(root: Path, registry: dict) -> dict:
    errors: list[str] = []
    checked_files = 0
    checked_anchors = 0
    manifest_path = root / registry["hash_manifest"]["path"]
    manifest_bytes = manifest_path.read_bytes()
    manifest_digest = sha256(manifest_bytes)
    if manifest_digest != registry["hash_manifest"]["sha256"]:
        errors.append("SOURCES.sha256 differs from the recorded manifest")
    manifest = read_manifest(manifest_path)
    for item in registry["files"]:
        relative = item["path"]
        path = root / relative
        if not path.is_file():
            errors.append(f"Missing selected file: {relative}")
            continue
        data = path.read_bytes()
        digest = sha256(data)
        if digest != item["sha256"]:
            errors.append(f"Recorded file SHA256 mismatch: {relative}")
        if digest != manifest.get(relative):
            errors.append(f"Source manifest SHA256 mismatch: {relative}")
        anchors = {
            token.rstrip(":")
            for token in DECLARATION.findall(data.decode("utf-8"))
        }
        for name in item["declarations"]:
            if name not in anchors:
                errors.append(f"Missing declaration anchor: {relative}::{name}")
            else:
                checked_anchors += 1
        checked_files += 1
    return {
        "source_root": str(root.resolve()),
        "source_manifest_sha256": manifest_digest,
        "files_checked": checked_files,
        "declaration_anchors_checked": checked_anchors,
        "passed": not errors,
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--submission", required=True, type=Path)
    parser.add_argument("--original", type=Path)
    parser.add_argument(
        "--registry", type=Path,
        default=Path(__file__).with_name("source_registry.json"),
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    registry_bytes = args.registry.read_bytes()
    registry = json.loads(registry_bytes)
    trees = {"committee": verify_tree(args.submission, registry)}
    if args.original is not None:
        trees["original"] = verify_tree(args.original, registry)
    result = {
        "schema_version": 1,
        "task": registry["task"],
        "source_pins": registry["source_pins"],
        "registry_sha256": sha256(registry_bytes),
        "selected_files": len(registry["files"]),
        "selected_declaration_anchors": sum(
            len(item["declarations"]) for item in registry["files"]
        ),
        "checks": trees,
        "passed": all(tree["passed"] for tree in trees.values()),
        "status": "file identity and declaration anchors only; no kernel replay",
        "kernel_replayed": False,
    }
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output is not None:
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
