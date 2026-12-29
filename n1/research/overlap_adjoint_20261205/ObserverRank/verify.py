#!/usr/bin/env python3
"""Rebuild the observer calculation from the actual U01/U02 and history sources."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
ROOT = RESEARCH.parents[1]
BASE = "fc6153ae448ef87632e3ca4d61661b96d6bc9e9e"
CONCURRENT = "54a0154a7813d974a9cbae2fa20dac752608868e"
PRIOR = HERE.parent / "CriticalHeights"
TREE = "db8935b052b9351ecfbefd82c3df088310e172bc"
OBSERVER = RESEARCH / "mass_gap_physical_observer_and_spectral_boundary_20261229"
CRITERION = RESEARCH / "mass_gap_u1_post_map140_actual_sources_20261229" / "notes"
SCOPE = RESEARCH / "mass_gap_d01_ultrasoft_inverse_observer_scope_dec29"
TEXTS = [
    CRITERION / "U07-positive-sea-actual-uncut-observer-source-criterion-dec30.md",
    SCOPE / "U07-frozen-scope-hold-half-observer-source-truncation-dec28.md",
    HERE.parent / "overlap_occupied_words_dec24.md",
    HERE.parent / "overlap_occupied_chain_dec24.md",
    HERE.parent / "overlap_division_insertions_dec24.md",
    HERE.parent / "overlap_division_birth_dec25.md",
    HERE.parent / "overlap_division_connected_dec24.md",
    HERE.parent / "overlap_short_distance_dec25.md",
    *(HERE.parent / ("overlap_schedule_" + f + "_dec26.md")
      for f in "step columns products translations limits reflection ratio".split()),
    *(HERE.parent / ("overlap_current_comparison_" + f + "_dec26.md")
      for f in "matching conditions pairs window".split()),
    *(HERE.parent / ("overlap_joint_schedule_" + f + "_dec26.md")
      for f in "limits variation local".split()),
]
MODULES = ["Observer" + name for name in
           ("Diagonal Band Mean Spectrum Tails Event Four Variance Concentration "
            "Probability Limit Borel Budget").split()]
IMPORT = re.compile(r"^import ([\w.]+)$", re.M)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def original(path, commit=BASE):
    name = path.relative_to(ROOT).as_posix()
    data = git("show", commit + ":" + name)
    if path.read_bytes() != data:
        raise ValueError("Changed source " + name)
    return data


def sources():
    key = PRIOR.relative_to(ROOT).as_posix()
    if git("rev-parse", BASE + ":" + key).decode().strip() != TREE:
        raise ValueError("CriticalHeights tree mismatch")
    donor = git("ls-tree", "-r", "--name-only", BASE, "--", key).decode().splitlines()
    for name in donor:
        original(ROOT / name)
    for path in TEXTS:
        original(path)
    original(RESEARCH / "mass_gap_u1_u07_fixed_height_20261229/README.md", CONCURRENT)
    earlier = runpy.run_path(str(PRIOR / "verify.py"))
    replay, checker, modules, names = earlier["sources"]()
    audit = runpy.run_path(str(checker["PRIOR"] / "verify.py"))["audit_names"]
    original(OBSERVER / "verify.py")
    other = runpy.run_path(str(OBSERVER / "verify.py"))
    spec = json.loads(original(OBSERVER / "sources.json"))
    graph = {name: v["imports"] for name, v in spec.items()
             if name.startswith("XuGap.Sprint07")}
    if len(graph) != 15:
        raise ValueError("Sprint07 scope")

    def add(name, data, reports):
        deps = IMPORT.findall(data.decode())
        if not deps or any(d not in modules and not d.startswith("Mathlib.") for d in deps):
            raise ValueError("Unresolved imports in " + name)
        if not reports or reports.intersection(names) or name in modules:
            raise ValueError("Declaration collision or missing audit in " + name)
        modules[name] = data, reports
        names.update(reports)

    for name in TopologicalSorter(graph).static_order():
        if name not in graph:
            if name not in modules:
                raise ValueError("Missing " + name)
            if modules[name][0] != original(ROOT / spec[name]["path"]):
                raise ValueError("Shared source mismatch " + name)
            continue
        item = spec[name]
        data = original(ROOT / item["path"])
        code = data.decode()
        printed = other["PRINT"].findall(code)
        if sha256(data).hexdigest() != item["sha256"] or len(printed) != item["prints"]:
            raise ValueError("Observer source or audits changed in " + name)
        if [d for d in IMPORT.findall(code) if not d.startswith("Mathlib.")] != graph[name]:
            raise ValueError("Observer imports changed in " + name)
        add(name, data, other["printed_names"](name, code, printed))
    if (len(modules), len(names)) != (172, 1106):
        raise ValueError("Observer donor scope")
    if {path.stem for path in HERE.glob("*.lean")} != set(MODULES):
        raise ValueError("ObserverRank module list mismatch")
    for name in MODULES:
        data = (HERE / (name + ".lean")).read_bytes()
        add(name, data, audit(data.decode()))
    if (len(modules), len(names)) != (185, 1159):
        raise ValueError("ObserverRank scope mismatch")
    print(f"PASS {len(donor)} CriticalHeights files, {len(TEXTS)} analytic inputs, "
          "concurrent note, 15 Sprint07 modules / 106 reports, "
          "13 local modules / 53 theorem reports.", flush=True)
    return replay, checker, modules, names


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--project", type=Path, default=RESEARCH / "mass_gap_formal_20261227")
    args = parser.parse_args()
    rebuild, checked, files, declarations = sources()
    if not args.sources_only:
        rebuild(args.project.resolve(), checked, files, declarations)
