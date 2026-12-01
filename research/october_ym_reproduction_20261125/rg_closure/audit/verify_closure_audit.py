#!/usr/bin/env python3
"""Check pinned source identities and finite warning-overlap combinatorics.

No Lean execution, analytic proof certification, or numerical probability test
is performed. Source paths are relative to the unchanged submission directory.
The finite combinatorial enumeration is exact over integers.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import sys


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_checks(root: Path, other: Path | None, registry: dict) -> list[dict]:
    manifest = {}
    for line in (root / "SOURCES.sha256").read_text(encoding="utf-8").splitlines():
        digest, path = line.split(maxsplit=1)
        manifest[path.lstrip("*")] = digest
    results = []
    for record in registry["sources"]:
        path = record["path"]
        raw = (root / path).read_bytes()
        digest = sha256(raw)
        if digest != record["sha256"] or digest != manifest.get(path):
            raise ValueError(f"Pinned SHA256/source manifest mismatch: {path}")
        content = raw.decode("utf-8")
        found = []
        for name in record["declarations"]:
            token = re.compile(
                r"(?m)^\s*(?:private\s+)?(?:noncomputable\s+)?"
                r"(?:def|abbrev|lemma|theorem|structure|class)\s+"
                + re.escape(name)
                + r"(?=[\s({:\[]|$)"
            )
            match = token.search(content)
            if not match:
                raise ValueError(f"Missing declared token {name!r}: {path}")
            found.append({"name": name, "line": content[:match.start()].count("\n") + 1})
        comparison = None
        if other is not None:
            comparison = sha256((other / path).read_bytes())
            if comparison != digest:
                raise ValueError(f"Archive copy mismatch: {path}")
        results.append({"path": path, "sha256": digest,
                        "manifest_match": True,
                        "second_copy_sha256": comparison,
                        "declaration_tokens": found})
    return results


def overlap_checks() -> dict:
    """All bipartite graphs up to 3 warnings and 4 coordinate witnesses.

    The forward degree bounds number of witness choices. The reverse degree
    bounds how many warnings a single chosen coordinate can serve. Every
    witness assignment is retained, including assignments with repetitions.
    """
    graphs = assignments = overlapping = empty_assignments = 0
    for warning_count in range(4):
        for coordinate_count in range(5):
            for mask in range(1 << (warning_count * coordinate_count)):
                graphs += 1
                neighborhoods = [
                    tuple(j for j in range(coordinate_count)
                          if mask & (1 << (i * coordinate_count + j)))
                    for i in range(warning_count)
                ]
                forward = max(map(len, neighborhoods), default=0)
                reverse = max(
                    (sum(j in row for row in neighborhoods)
                     for j in range(coordinate_count)), default=0
                )
                expected = math.prod(map(len, neighborhoods))
                assert expected <= forward ** warning_count
                actual = 0
                for chosen in itertools.product(*neighborhoods):
                    actual += 1
                    assignments += 1
                    distinct = len(set(chosen))
                    assert distinct <= warning_count
                    assert warning_count <= distinct * reverse
                    if distinct < warning_count:
                        overlapping += 1
                    if warning_count == 0:
                        empty_assignments += 1
                assert actual == expected
    return {
        "maximum_warnings": 3,
        "maximum_coordinate_indices": 4,
        "graphs_checked": graphs,
        "witness_assignments_checked": assignments,
        "overlapping_assignments_checked": overlapping,
        "empty_assignments_checked": empty_assignments,
        "arithmetic": "exact nonnegative integers",
        "claims_checked": [
            "number of maps = product of forward neighborhood sizes",
            "number of maps <= maximum forward degree ^ number of warnings",
            "number of distinct chosen coordinates <= number of warnings",
            "number of warnings <= distinct coordinates * maximum reverse degree",
        ],
        "scope": "finite regression check; all-cardinality argument is in the note",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--second-copy", type=Path)
    parser.add_argument("--registry", type=Path,
                        default=Path(__file__).with_name("physical_warning_source_registry.json"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    registry = json.loads(args.registry.read_text(encoding="utf-8"))
    result = {
        "status": "pass",
        "task": "october-pure-reproduction",
        "author": "ChatGPT, GPT-6 Astra Pro, closure_audit; operator Li Botao",
        "source_pin": registry["source_pin"],
        "source_root": str(args.source_root.resolve()),
        "second_copy": str(args.second_copy.resolve()) if args.second_copy else None,
        "registry_sha256": sha256(args.registry.read_bytes()),
        "sources": source_checks(args.source_root, args.second_copy, registry),
        "finite_combinatorics": overlap_checks(),
        "limitations": [
            "Hashes and declaration tokens do not verify proof terms or semantic dependencies.",
            "No Lean, Comparator, Gaussian integration or infinite-volume computation was run.",
            "Finite graph enumeration is not a proof of uniform analytic RG closure.",
        ],
        "command": [sys.executable, *sys.argv],
    }
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    print(json.dumps({"status": "pass", "source_files": len(result["sources"]),
                      "declaration_tokens": sum(len(s["declaration_tokens"]) for s in result["sources"]),
                      **result["finite_combinatorics"]}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
