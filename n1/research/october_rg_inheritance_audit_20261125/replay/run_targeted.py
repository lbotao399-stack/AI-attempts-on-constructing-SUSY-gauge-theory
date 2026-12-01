#!/usr/bin/env python3
"""Replay bounded October blocking declarations with unchanged pinned sources.

This is not the full October endpoint build or a Comparator run.  Use a separate
checkout: Lake writes generated dependency/build artifacts below that checkout.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import time


UPSTREAM = "3456e5e75cf8d4cd558955a5c7638fba2d68f464"
MAJORANA_COMMIT = "124467b82fc5ba98dd409255d531951a3e848a69"
MAJORANA_BLOB = "df2ed3fe3b483d9dc15ab50485ec85880cf6faf1"
MAJORANA_SHA256 = "9d197fd7c55fda81eff419b95ea05071a1ee727a1d929c6722e17c80fefae1e8"
TARGETS = ["YM.RG.Push", "YM.RG.History", "YM.Branch.Covariant"]
UPSTREAM_DECLARATIONS = [
    "YM.RG.StepData.isKernel", "YM.RG.StepData.push_integral",
    "YM.RG.StepData.push_integrable", "YM.RG.StepData.channel",
    "YM.RG.StepData.covary", "YM.RG.Calendar.blocks_go",
    "YM.RG.History.partition_eq",
]
MAJORANA_DECLARATIONS = [
    "YM.OctoberReview.push_signed_distance",
    "YM.OctoberReview.history_signed_distance",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_text(source: Path, *arguments: str) -> str:
    return subprocess.check_output(["git", "-C", str(source), *arguments], text=True).strip()


def source_integrity(source: Path) -> dict:
    assert git_text(source, "rev-parse", "HEAD") == UPSTREAM, "wrong upstream revision"
    assert not git_text(source, "diff", "HEAD", "--"), "tracked upstream source changed"
    count = 0
    for row in (source / "SOURCES.sha256").read_text().splitlines():
        expected, name = row.split(maxsplit=1)
        path = source / name.lstrip("*")
        assert digest(path) == expected, f"source digest mismatch: {name}"
        count += 1
    return {"manifest_entries_checked": count, "manifest_sha256": digest(source / "SOURCES.sha256"), "passed": True}


def local_closure(source: Path) -> tuple[list[str], list[str]]:
    pending = TARGETS.copy()
    seen, external = set(), set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        path = source / (module.replace(".", "/") + ".lean")
        if not path.is_file():
            external.add(module)
            continue
        seen.add(module)
        for line in path.read_text().splitlines():
            if re.match(r"^\s*(public\s+)?import\s", line):
                pending.extend(re.sub(r"^\s*(public\s+)?import\s+", "", line).split("--")[0].split())
    return sorted(seen), sorted(external)


def parse_reports(text: str, expected: list[str]) -> dict:
    reports = {}
    for name, contents in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        reports[name] = [word.strip() for word in contents.replace("\n", " ").split(",") if word.strip()]
    for name in expected:
        assert name in reports, f"missing axiom report: {name}"
        assert set(reports[name]) <= ALLOWED_AXIOMS, f"unapproved axiom in {name}"
    return {name: reports[name] for name in expected}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--lake", type=Path, required=True)
    parser.add_argument("--majorana-source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--download-cache", action="store_true")
    parser.add_argument("--timeout", type=int, default=1200, help="seconds per command")
    args = parser.parse_args()
    args.source, args.lake, args.majorana_source, args.output = (
        p.resolve() for p in [args.source, args.lake, args.majorana_source, args.output])
    args.output.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["PATH"] = str(args.lake.parent) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    report = {
        "status": "running", "upstream_commit": UPSTREAM,
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "platform": platform.platform(),
        "majorana_input_commit": MAJORANA_COMMIT,
        "majorana_source_git_blob": MAJORANA_BLOB,
        "majorana_source_sha256": MAJORANA_SHA256,
        "source_build_present_at_start": (args.source / ".lake/build").exists(),
        "commands": [], "scope": "Targeted compilation and axiom reports only; no full endpoint, no Comparator, no Majorana RG induction.",
        "attribution": "Li Botao, human operator; GPT-6 Astra Pro lean_replay agent, independent AI replay.",
    }
    output_file = args.output / "result.json"

    def save() -> None:
        output_file.write_text(json.dumps(report, indent=2) + "\n")

    def run(arguments: list[str], label: str) -> str:
        start = time.monotonic()
        log = args.output / (label + ".log")
        with log.open("w") as handle:
            process = subprocess.Popen(arguments, cwd=args.source, env=env,
                                       stdout=handle, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                code = process.wait(timeout=args.timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                code = 124
        report["commands"].append({"arguments": arguments, "exit_code": code,
                                   "wall_seconds": round(time.monotonic() - start, 3),
                                   "log": log.name, "log_sha256": digest(log)})
        save()
        assert code == 0, f"{label} failed, exit {code}"
        return log.read_text()

    try:
        report["integrity_before"] = source_integrity(args.source)
        assert digest(args.majorana_source) == MAJORANA_SHA256, "Majorana source differs from pinned bytes"
        report["toolchain"] = run([str(args.lake.parent / "lean"), "--version"], "toolchain").strip()
        assert "version 4.32.0," in report["toolchain"], "wrong Lean version"
        local, external = local_closure(args.source)
        report["project_modules"] = local
        report["external_module_roots"] = external
        if args.download_cache:
            run([str(args.lake), "exe", "cache", "get", *external], "cache")
        run([str(args.lake), "build", *["+" + m for m in TARGETS]], "upstream_build")
        pins = json.loads((args.source / "lake-manifest.json").read_text())["packages"]
        report["dependency_revisions"] = []
        for pin in pins:
            dependency = args.source / ".lake/packages" / pin["name"]
            actual = git_text(dependency, "rev-parse", "HEAD")
            assert actual == pin["rev"], f"dependency revision changed: {pin['name']}"
            assert not git_text(dependency, "diff", "HEAD", "--"), f"dependency source changed: {pin['name']}"
            report["dependency_revisions"].append({"name": pin["name"], "revision": actual})
        audit = Path(__file__).with_name("TargetedKernel.lean").resolve()
        text = run([str(args.lake), "env", "lean", str(audit)], "upstream_declarations")
        report["upstream_axioms"] = parse_reports(text, UPSTREAM_DECLARATIONS)
        text = run([str(args.lake), "env", "lean", str(args.majorana_source)], "majorana_signed_kernel")
        report["majorana_axioms"] = parse_reports(text, MAJORANA_DECLARATIONS)
        report["integrity_after"] = source_integrity(args.source)
        report["audit_source_sha256"] = digest(audit)
        report["runner_sha256"] = digest(Path(__file__))
        report["status"] = "passed"
    except Exception as error:
        report["status"], report["error"] = "failed", str(error)
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save()
        raise
    report["finished_utc"] = datetime.now(timezone.utc).isoformat()
    save()
    print(output_file)


if __name__ == "__main__":
    main()
