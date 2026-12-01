#!/usr/bin/env python3
"""Check an explicitly inspected Lean-source registry. This never runs Lean.

The checker verifies whole-file SHA-256 and exact declaration tokens on the
recorded lines. Its lexical comment/string masking is deliberately limited:
it is not a Lean parser, namespace resolver, elaborator, or dependency checker.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys


DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom)"
    r"[ \t]+(?P<token>[^\s:({\[]+)",
    re.MULTILINE,
)


def mask_comments_and_strings(source: str) -> str:
    """Preserve positions, blanking nested /- -/, -- comments, and strings."""
    output = list(source)
    position = 0
    block_depth = 0
    in_line = False
    in_string = False

    def blank(index: int) -> None:
        if source[index] not in "\r\n":
            output[index] = " "

    while position < len(source):
        pair = source[position : position + 2]
        current = source[position]
        if block_depth:
            if pair == "/-":
                blank(position)
                blank(position + 1)
                block_depth += 1
                position += 2
            elif pair == "-/":
                blank(position)
                blank(position + 1)
                block_depth -= 1
                position += 2
            else:
                blank(position)
                position += 1
        elif in_line:
            blank(position)
            in_line = current not in "\r\n"
            position += 1
        elif in_string:
            blank(position)
            if current == "\\" and position + 1 < len(source):
                blank(position + 1)
                position += 2
            else:
                if current == '"':
                    in_string = False
                position += 1
        elif pair == "/-":
            blank(position)
            blank(position + 1)
            block_depth = 1
            position += 2
        elif pair == "--":
            blank(position)
            blank(position + 1)
            in_line = True
            position += 2
        elif current == '"':
            blank(position)
            in_string = True
            position += 1
        else:
            position += 1
    if block_depth or in_string:
        raise ValueError("unterminated comment or string in lexical input")
    return "".join(output)


def declarations(source: str) -> list[dict[str, object]]:
    masked = mask_comments_and_strings(source)
    return [
        {
            "kind": match.group("kind"),
            "token": match.group("token"),
            "line": source.count("\n", 0, match.start("kind")) + 1,
        }
        for match in DECLARATION.finditer(masked)
    ]


def lexical_controls() -> None:
    sample = '''-- theorem target : True := by trivial
/- def target := 0
   /- theorem target : True := by trivial -/
   lemma target := 0 -/
def text := "-- a string /- and escaped quote \\\" -/"
lemma target_extra : True := by trivial
private theorem target : True := by trivial
def other := "
theorem target : True := by trivial
"
'''
    found = [row for row in declarations(sample) if row["token"] == "target"]
    expected = [{"kind": "theorem", "token": "target", "line": 7}]
    if found != expected:
        raise ValueError(f"lexical negative controls failed: {found!r}")


def safe_path(root: Path, relative: str) -> Path:
    parts = PurePosixPath(relative)
    if parts.is_absolute() or ".." in parts.parts:
        raise ValueError(f"unsafe registry path: {relative!r}")
    candidate = (root / relative).resolve()
    if not candidate.is_relative_to(root.resolve()):
        raise ValueError(f"registry path escapes source root: {relative!r}")
    return candidate


def verify(registry: dict, source_root: Path, archive_root: Path | None) -> dict:
    lexical_controls()
    failures: list[str] = []
    file_results: list[dict] = []
    seen_ids: set[str] = set()
    declaration_count = 0
    archive_count = 0
    for entry in registry["files"]:
        relative = entry["path"]
        row: dict = {"path": relative}
        try:
            path = safe_path(source_root, relative)
            data = path.read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            row["sha256"] = digest
            row["hash_matches"] = digest == entry["sha256"]
            if not row["hash_matches"]:
                failures.append(f"SHA-256 mismatch: {relative}")
            parsed = declarations(data.decode("utf-8"))
            row["declarations_checked"] = len(entry["declarations"])
            for expected in entry["declarations"]:
                declaration_count += 1
                identifier = expected["id"]
                if identifier in seen_ids:
                    failures.append(f"duplicate declaration ID: {identifier}")
                seen_ids.add(identifier)
                wanted = {key: expected[key] for key in ("kind", "token", "line")}
                exact = [observed for observed in parsed if observed == wanted]
                if len(exact) != 1:
                    failures.append(
                        f"exact declaration absent at recorded line: {relative}:"
                        f"{expected['line']} {expected['kind']} {expected['token']}"
                    )
            archive_relative = entry.get("archive_path")
            if archive_root is not None and archive_relative is not None:
                archive_digest = hashlib.sha256(
                    safe_path(archive_root, archive_relative).read_bytes()
                ).hexdigest()
                archive_count += 1
                row["archive_sha256"] = archive_digest
                row["archive_matches"] = archive_digest == entry["sha256"]
                if not row["archive_matches"]:
                    failures.append(f"original archive differs: {relative}")
        except (OSError, UnicodeError, ValueError) as error:
            failures.append(f"{relative}: {error}")
        file_results.append(row)

    for edge in registry.get("supplier_edges", []):
        for key in ("consumer", "supplier"):
            if edge[key] not in seen_ids:
                failures.append(f"edge references unregistered {key}: {edge[key]}")

    return {
        "status": "pass" if not failures else "fail",
        "claim": "Whole-file identity and exact source-declaration token checks only",
        "lean_run": False,
        "proof_verified": False,
        "supplier_edges_semantically_verified_by_checker": False,
        "expected_review_commit": registry["source"]["review_commit"],
        "expected_original_commit": registry["source"]["original_commit"],
        "commit_authentication": "Expected pins recorded; this checker does not contact GitHub or authenticate Git history",
        "files_checked": len(file_results),
        "declarations_checked": declaration_count,
        "inspection_counts": dict(Counter(
            declaration["inspection"]
            for entry in registry["files"]
            for declaration in entry["declarations"]
        )),
        "archive_files_checked": archive_count,
        "supplier_edges_referentially_checked": len(registry.get("supplier_edges", [])),
        "lexical_negative_controls": "pass",
        "failures": failures,
        "files": file_results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--archive-root", type=Path)
    parser.add_argument("--registry", type=Path, default=Path(__file__).with_name("source_registry.json"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify(json.loads(args.registry.read_text(encoding="utf-8")), args.source_root, args.archive_root)
    if args.output:
        args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    summary = {key: value for key, value in result.items() if key != "files"}
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return 0 if result["status"] == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
