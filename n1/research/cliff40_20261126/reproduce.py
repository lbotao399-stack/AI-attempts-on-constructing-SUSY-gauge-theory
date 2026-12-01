#!/usr/bin/env python3
"""Replay the three exact finite certificates without changing their bytes.

This checks the declared finite algebra. It neither verifies the analytic
proofs nor establishes a physical chart, an admitted trajectory, or a score.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    jobs = (
        ("03/verify_admitted_history.py", (), "03/exact_certificate.json", True),
        ("08/verify_moving_majorana_invoices.py", ("--check",),
         "08/moving_majorana_certificate.json", False),
        ("10/verify_marked_responses.py", ("--check",),
         "10/marked_response_certificate.json", False),
    )
    results = []
    for script, arguments, certificate, compare_stdout in jobs:
        script_path = HERE / script
        certificate_path = HERE / certificate
        before = certificate_path.read_bytes()
        command = [sys.executable, "-I", "-B", str(script_path), *arguments]
        run = subprocess.run(command, cwd=ROOT, capture_output=True,
                             check=False, timeout=60)
        if run.returncode:
            raise RuntimeError(
                f"{script}: exit {run.returncode}\n"
                + run.stdout.decode("utf-8", errors="replace")
                + run.stderr.decode("utf-8", errors="replace"))
        if before != certificate_path.read_bytes():
            raise RuntimeError(f"{script} changed its frozen certificate")
        if compare_stdout and run.stdout != before:
            raise RuntimeError(f"{script}: exact replay differs from certificate")
        json.loads(before)
        results.append({
            "script": script,
            "arguments": list(arguments),
            "exit_code": run.returncode,
            "script_sha256": sha256(script_path.read_bytes()).hexdigest(),
            "certificate": certificate,
            "certificate_sha256": sha256(before).hexdigest(),
            "certificate_unchanged": True,
            "exact_certificate_match": True,
            "stderr": run.stderr.decode("utf-8"),
            "stdout": ("Exact certificate bytes matched" if compare_stdout
                       else run.stdout.decode("utf-8").strip()),
        })
    import sympy
    result = {
        "schema_version": 1,
        "input_main": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "human_operator": "Li Botao",
        "replayed_by": "ChatGPT GPT-6 Astra Pro /root",
        "python": platform.python_version(),
        "sympy": sympy.__version__,
        "arithmetic": "exact rational, integer and rational-complex symbolic algebra",
        "results": results,
        "new_lean_declarations": [],
        "lean_build_run": False,
        "analytic_proof_certification": False,
        "physical_chart_or_trajectory_verified": False,
        "score_change_requested": False,
        "status": "passed",
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
