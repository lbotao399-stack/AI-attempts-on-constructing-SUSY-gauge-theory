#!/usr/bin/env python3
"""Recompile the exact scalar-root proof with a documented narrow import.

The leading `import Mathlib` is replaced by `import YM.RG.Push`; a provenance
notice and axiom commands are appended. The upstream definitions and proof
bodies are unchanged. This is an adapter replay, not a build of the original
Root.lean import environment.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


SOURCE_SHA256 = "53bd70a7217f1bc9cd62bcf037a481a58c2acbd15695f36a6cd09f44d914ff11"
UPSTREAM = "3456e5e75cf8d4cd558955a5c7638fba2d68f464"
NAMES = ["Response.inverse", "Response.posterior", "Response.continuous",
         "solve", "Response.balance", "Response.balance_solve"]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--lake", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.source, args.lake, args.output = (p.resolve() for p in [args.source, args.lake, args.output])
    args.output.mkdir(parents=True, exist_ok=False)
    original = args.source / "YM/UVNext/COUPLING_RESET/Root.lean"
    assert sha(original) == SOURCE_SHA256
    assert subprocess.check_output(["git", "-C", str(args.source), "rev-parse", "HEAD"], text=True).strip() == UPSTREAM
    text = original.read_text()
    assert text.startswith("import Mathlib\n")
    text = text.replace("import Mathlib\n", "import YM.RG.Push\n", 1)
    text += """\n/-!
AUDIT ADAPTER; SPDX-License-Identifier: Apache-2.0.
Derived from OpenAI-YM-20261028 at
3456e5e75cf8d4cd558955a5c7638fba2d68f464,
YM/UVNext/COUPLING_RESET/Root.lean.
Modification: replace its initial import Mathlib by import YM.RG.Push,
then append this notice and the six axiom reports below. Every original
definition and proof body above is unchanged. The original LICENSE and
NOTICE are included in ../upstream_license/.
Adaptation and replay: GPT-6 Astra Pro lean_replay agent, under human
operator Li Botao, 2026-11-25, Issue #110. This is not a full RG replay.
-/\n"""
    for name in NAMES:
        text += "\n#print axioms YM.UVNext.CouplingReset." + name + "\n"
    generated = args.output / "ScalarRootReplay.lean"
    generated.write_text(text)
    env = os.environ.copy()
    env["PATH"] = str(args.lake.parent) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    version = subprocess.check_output([str(args.lake.parent / "lean"), "--version"], env=env, text=True).strip()
    assert "version 4.32.0," in version
    command = [str(args.lake), "env", "lean", str(generated)]
    record = {"status": "running", "started_utc": datetime.now(timezone.utc).isoformat(),
              "toolchain": version, "upstream_commit": UPSTREAM,
              "source": "YM/UVNext/COUPLING_RESET/Root.lean", "source_sha256": SOURCE_SHA256,
              "adaptation": "Replace the initial import Mathlib with import YM.RG.Push; append an explicit provenance/modification notice and six #print axioms commands. All original definitions and proof bodies are unchanged.",
              "scope": "Six scalar-response lemmas only; no Income, Remainder, signed-density positivity, or full nonlinear RG step.",
              "arguments": command, "generated_sha256": sha(generated),
              "runner_sha256": sha(Path(__file__))}
    start = time.monotonic()
    result = subprocess.run(command, cwd=args.source, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    log = args.output / "scalar_root.log"
    log.write_text(result.stdout)
    record.update(exit_code=result.returncode, wall_seconds=round(time.monotonic() - start, 3),
                  log_sha256=sha(log), finished_utc=datetime.now(timezone.utc).isoformat())
    reports = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout):
        reports[name] = [a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()]
    expected = {"YM.UVNext.CouplingReset." + name for name in NAMES}
    passed = (result.returncode == 0 and set(reports) == expected and
              all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in reports.values()) and
              sha(original) == SOURCE_SHA256)
    record.update(status="passed" if passed else "failed", axiom_reports=reports)
    report = args.output / "result.json"
    report.write_text(json.dumps(record, indent=2) + "\n")
    print(report)
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
