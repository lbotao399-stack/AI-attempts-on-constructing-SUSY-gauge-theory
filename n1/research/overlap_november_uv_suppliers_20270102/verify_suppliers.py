#!/usr/bin/env python3
"""Replay all finite and algebraic verification checks for the self-contained UV/cell/positivity supplier proofs."""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="2", OMP_NUM_THREADS="2")

EXPECTED_MODULES = {
    "block_kernel_and_predictors.md": 4,
    "wilson_linear_flow.md": 6,
    "stationary_recursion_and_symbols.md": 5,
    "local_energy_and_window_gram.md": 5,
    "polymer_regrouping_and_cluster_bounds.md": 4,
    "inherited_contraction_and_cumulants.md": 5,
    "wilson_startup_and_varying_schedule.md": 4,
    "cell_complex_and_forest_fubini.md": 4,
    "pure_gauge_running_and_positivity_descent.md": 4,
}


def check_proof_documents() -> None:
    for name, expected_sections in EXPECTED_MODULES.items():
        path = ROOT / name
        assert path.is_file(), f"Missing proof module: {name}"
        text = path.read_text(encoding="utf-8")
        urls = re.findall(r"https?://\S+", text)
        assert not urls, f"{name} contains external URL(s): {urls}"
        secs = [int(m) for m in re.findall(r"^##\s+(\d+)\.", text, re.MULTILINE)]
        assert secs == list(range(1, expected_sections + 1)), (
            f"{name} section numbering mismatch: got {secs}, expected 1..{expected_sections}"
        )
    print(f"PASS proof-module audit: {len(EXPECTED_MODULES)} self-contained modules, 0 external URLs")


def main() -> None:
    check_proof_documents()
    scripts = sorted((ROOT / "checks").glob("check_*.py"))
    assert len(scripts) == 4, f"Expected 4 check scripts, found {len(scripts)}"
    for script in scripts:
        print("+", script.relative_to(ROOT), flush=True)
        subprocess.run([sys.executable, "-I", "-B", "-W", "error", str(script)], cwd=ROOT, env=ENV, check=True)
    print("PASS all supplier checks with -I -B -W error")


if __name__ == "__main__":
    main()
