#!/usr/bin/env python3
"""Check the written donors and rebuild the exact U1 and critical-height proofs."""
import argparse
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
ROOT = RESEARCH.parents[1]
BASE = "fa2570c4ae00f0642eebfcf563eb750bad8ab5b1"
PROOF = HERE.parent / "PositiveHistory"
PREVIOUS = "d79dad92e09bb2b704a76d51bc0ee5f0d6c21d4e"
EARLIER = RESEARCH / "mass_gap_d01_original_critical_log_source_and_borel_20261229"
MODULES = "CriticalLine CriticalCells CriticalMean CriticalStage CriticalResponse".split()
TEXTS = [
    EARLIER / "D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md",
    EARLIER / "D01-common-original-bare-trajectory-all-Holder-height-diagonal-dec28.md",
    EARLIER / "D01-original-opposite-source-ultrasoft-tail-and-critical-log-annulus-dec28.md",
    EARLIER / "U08-frozen-criterion-independent-half-grade-scope-dec28.md",
    *(HERE.parent / ("overlap_window_" + f + "_dec28.md")
      for f in "probe interval product isometry tangent".split()),
    HERE.parent / "overlap_schedule_common_dec26.md",
    HERE.parent / "overlap_deletion_product_dec28.md",
    HERE.parent / "overlap_order_running_dec26.md",
    HERE.parent / "spectral_mass.md",
]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def same(path):
    name = path.relative_to(ROOT).as_posix()
    if path.read_bytes() != git("show", BASE + ":" + name):
        raise ValueError("Changed source " + name)


def sources():
    key = PROOF.relative_to(ROOT).as_posix()
    if git("rev-parse", BASE + ":" + key).decode().strip() != PREVIOUS:
        raise ValueError("Unexpected PositiveHistory tree")
    donors = git("ls-tree", "-r", "--name-only", BASE, "--", key).decode().splitlines()
    for path in donors:
        same(ROOT / path)
    for path in TEXTS:
        same(path)
    prior = runpy.run_path(str(PROOF / "verify.py"))
    checker, modules, names = prior["sources"]()
    audit = runpy.run_path(str(checker["PRIOR"] / "verify.py"))["audit_names"]
    if {path.stem for path in HERE.glob("*.lean")} != set(MODULES):
        raise ValueError("Unexpected module list")
    for module in MODULES:
        data = (HERE / (module + ".lean")).read_bytes()
        text = data.decode()
        deps = prior["IMPORT"].findall(text)
        if not deps or not set(deps) <= set(modules):
            raise ValueError("Unexpected imports in " + module)
        reports = audit(text)
        if not reports or names.intersection(reports) or module in modules:
            raise ValueError("Declaration collision or missing report in " + module)
        modules[module] = data, reports
        names.update(reports)
    if (len(modules), len(names)) != (157, 1000):
        raise ValueError("Unexpected proof scope")
    print(f"PASS {len(donors)} previous files and {len(TEXTS)} additional inputs, "
          "5 new modules, 13 new reports.", flush=True)
    return prior["replay"], checker, modules, names


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--project", type=Path, default=RESEARCH / "mass_gap_formal_20261227")
    args = parser.parse_args()
    rebuild, checked, files, declarations = sources()
    if not args.sources_only:
        rebuild(args.project.resolve(), checked, files, declarations)
