#!/usr/bin/env python3
"""Inspect an ongoing official replay without editing its state or compiling.

Module counts and live log growth are progress evidence, never theorem checks.
The script reads the exact default-target import closure of the source tree.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import tomllib


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inspect(source, run):
    receipt_path = run / "result.json"
    receipt = json.loads(receipt_path.read_text())
    manifest = tomllib.loads((source / "lakefile.toml").read_text())
    roots = [root for library in manifest["lean_lib"]
             if library["name"] in manifest["defaultTargets"]
             for root in library.get("roots", [library["name"]])]
    sources = {str(path.relative_to(source).with_suffix("")).replace("/", "."): path
               for path in source.rglob("*.lean") if ".lake" not in path.parts}
    visited, external, todo = set(), set(), roots.copy()
    while todo:
        name = todo.pop()
        if name in visited:
            continue
        if name not in sources:
            external.add(name)
            continue
        visited.add(name)
        for line in sources[name].read_text().splitlines():
            match = re.match(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(.+)", line)
            if match:
                for token in match.group(1).split("--", 1)[0].split():
                    if re.fullmatch(r"[A-Za-z0-9_.]+", token):
                        todo.append(token)
    objects_root = source / ".lake/build/lib/lean"
    objects = {str(path.relative_to(objects_root).with_suffix("")).replace("/", ".")
               for path in objects_root.rglob("*.olean")}
    log_path = run / "submission-build.log"
    log = log_path.read_text(errors="replace") if log_path.exists() else ""
    built = set(re.findall(r"Built ([A-Za-z0-9_.]+) \(", log))
    commands = receipt.get("commands", [])
    official_endpoints = ["comparator-submission", "comparator-acceptance", "comparator-ope"]
    successful = {command["name"] for command in commands
                  if command.get("exit_code") == 0 and command.get("expected_behavior") is True}
    return {
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "human_operator": "Li Botao",
        "ai_system": "ChatGPT GPT-6 Astra Pro",
        "agent": "replay_recovery",
        "task": "october-pure-reproduction / Issue 112",
        "source": str(source),
        "source_review_pin": "b379615f559643d30b49fb2e05e1efb83d755fc8",
        "original_submission_pin": "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
        "prior_official_run": str(run),
        "recorded_status": receipt["status"],
        "recorded_stage": receipt["stage"],
        "receipt_sha256_at_observation": sha256(receipt_path),
        "default_roots": roots,
        "local_source_modules": len(sources),
        "local_modules_in_default_import_closure": len(visited),
        "present_objects_in_default_import_closure": len(visited & objects),
        "missing_objects_in_default_import_closure": len(visited - objects),
        "log_unique_successfully_built_modules": len(built),
        "log_bytes": log_path.stat().st_size if log_path.exists() else 0,
        "log_modified_utc": datetime.fromtimestamp(log_path.stat().st_mtime, timezone.utc).isoformat()
                            if log_path.exists() else None,
        "last_build_lines": log.splitlines()[-5:],
        "commands": commands,
        "successful_official_comparator_endpoints": [name for name in official_endpoints if name in successful],
        "full_official_replay_passed": (receipt["status"] == "passed" and
                                         receipt["stage"] == "all" and
                                         all(name in successful for name in official_endpoints)),
        "storage_bytes": shutil.disk_usage(source)._asdict(),
        "source_modified_by_inspector": False,
        "prior_receipt_modified_by_inspector": False,
        "limitations": [
            "Static import-graph/module counts do not check theorem statements or proof objects.",
            "A running receipt is not a complete or successful replay.",
            "The Lake job counter includes external dependencies and expands while scheduling; it is not the project-module denominator.",
            "Process namespaces can hide the active build from a separate exec session; live log growth is independent progress evidence."
        ]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = inspect(args.source.resolve(), args.run.resolve())
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
