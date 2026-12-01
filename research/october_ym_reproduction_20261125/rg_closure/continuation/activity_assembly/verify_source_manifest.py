#!/usr/bin/env python3
"""Verify the selected source files and exact declaration anchors.

This is an identity/provenance check, not a Lean build or a semantic proof.
The registry deliberately covers the sources cited in one derivation only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


DECLARATION = re.compile(
    r"^\s*(?:@\[[^\n]*?\]\s*)?"
    r"(?:(?:private|protected|noncomputable|unsafe)\s+)*"
    r"(?:def|abbrev|lemma|theorem|structure)\s+([^\s:(]+)",
    re.MULTILINE,
)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def inventory(path: Path) -> dict[str, str]:
    entries: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, relative = line.split(None, 1)
        relative = relative.lstrip("*")
        if not re.fullmatch(r"[0-9a-f]{64}", expected):
            raise ValueError(f"Invalid inventory digest: {relative}")
        if relative in entries and entries[relative] != expected:
            raise ValueError(f"Conflicting inventory entries: {relative}")
        entries[relative] = expected
    return entries


def verify(root: Path, manifest: dict) -> dict:
    errors: list[str] = []
    inventory_path = root / manifest["source_inventory"]["path"]
    inventory_digest = digest(inventory_path.read_bytes())
    if inventory_digest != manifest["source_inventory"]["sha256"]:
        errors.append("SOURCES.sha256 does not match the pinned inventory")
    entries = inventory(inventory_path)
    file_count = 0
    anchor_count = 0
    for item in manifest["files"]:
        relative = item["path"]
        path = root / relative
        if not path.is_file():
            errors.append(f"Missing file: {relative}")
            continue
        data = path.read_bytes()
        actual = digest(data)
        if actual != item["sha256"]:
            errors.append(f"Selected-file digest differs: {relative}")
        if actual != entries.get(relative):
            errors.append(f"Original inventory digest differs: {relative}")
        declarations = set(DECLARATION.findall(data.decode("utf-8")))
        for name in item["declarations"]:
            if name not in declarations:
                errors.append(f"Missing declaration: {relative}::{name}")
            else:
                anchor_count += 1
        file_count += 1
    return {
        "source_root": str(root.resolve()),
        "inventory_sha256": inventory_digest,
        "selected_files_checked": file_count,
        "declaration_anchors_checked": anchor_count,
        "passed": not errors,
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--committee", type=Path, required=True)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument(
        "--manifest", type=Path,
        default=Path(__file__).with_name("source_manifest.json"),
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    manifest_bytes = args.manifest.read_bytes()
    manifest = json.loads(manifest_bytes)
    checks = {
        "committee": verify(args.committee, manifest),
        "original": verify(args.original, manifest),
    }
    result = {
        "schema_version": 1,
        "task": manifest["task"],
        "mathematical_input": manifest["mathematical_input"],
        "source_pins": manifest["source_pins"],
        "source_manifest_sha256": digest(manifest_bytes),
        "checks": checks,
        "passed": all(value["passed"] for value in checks.values()),
        "kernel_replayed": False,
        "scope": "Selected file identity and declaration anchors only",
    }
    output = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    print(output, end="")
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
