#!/usr/bin/env python3
"""Validate the cited sources and rebuild only this packet in a clean Lean root."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parents[1]
XU = RESEARCH / "mass_gap_formal_20261227"
BASE = "e2626ba05867d737cdfd5a6bf0c4c466e6c7a78a"
ADJ = RESEARCH / "overlap_adjoint_20261205"
PINS = [
    ADJ / "CriticalHeights", ADJ / "PositiveHistory",
    RESEARCH / "mass_gap_d01_vanishing_sea_mass_20261229",
    RESEARCH / "mass_gap_d01_common_residual_trajectory_20261229",
    RESEARCH / "mass_gap_d01_unbalanced_and_single_filtered_tv_dec29",
    RESEARCH / "mass_gap_effective_frame_guarded_kinetic_raw_likelihood_sources_20261230"
    / "B1" / "D01-851-actual-odd-complete-retained-rank-deep-height-source-dec30.md",
    RESEARCH / "mass_gap_d01_original_critical_log_source_and_borel_20261229"
    / "D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md",
    *(ADJ / (name + ".md") for name in (
        "overlap_division_square_dec24", "overlap_division_variation_dec24",
        "overlap_division_retained_dec24", "overlap_occupied_words_dec24",
        "overlap_window_contacts_dec28", "overlap_window_probe_dec28",
        "overlap_window_interval_dec28", "overlap_joint_schedule_variation_dec26",
        "overlap_division_joint_dec24", "overlap_joint_roots_dec24",
        "overlap_joint_schedule_table_dec26", "overlap_joint_schedule_contacts_dec26")),
    *(XU / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")),
]
PREFIX = "ExteriorRead."
ENTRY = PREFIX + "Conclusion"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
DECL = re.compile(r"^(?:noncomputable )?(?:lemma|theorem|structure|def) ([\w']+)", re.M)
QUERY = re.compile(r"^#print axioms ([\w.']+)$", re.M)
IMPORT = re.compile(r"^import ([\w.]+)$", re.M)


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, env=env, timeout=1800)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def fingerprint(data):
    return sha256(json.dumps(data, sort_keys=True, indent=2).encode() + b"\n").hexdigest()


def sources(out):
    pins = [p.relative_to(ROOT).as_posix() for p in PINS]
    refs = {}
    for row in run(ROOT, "git", "ls-tree", "-r", BASE, "--", *pins).splitlines():
        meta, path = row.split("\t", 1)
        f = ROOT / path
        check(f.is_file() and not f.is_symlink(), path)
        check(run(ROOT, "git", "hash-object", "--", path) == meta.split()[2], path)
        refs[path] = meta.split()[2]
    for name in pins:
        check(any(p == name or p.startswith(name + "/") for p in refs), name)
    print(f"Analytic input files {len(refs)}, sha256 {fingerprint(refs)}", flush=True)
    graph, names, digests = {}, {}, {}
    (out / "ExteriorRead").mkdir()
    for f in sorted(HERE.glob("*.lean")):
        key = PREFIX + f.stem
        data = f.read_bytes()
        src = data.decode()
        imports = IMPORT.findall(src)
        check(imports and all(x.startswith((PREFIX, "Mathlib.")) for x in imports), f)
        check(len(imports) == len(re.findall(r"(?m)^import\b", src)), f)
        graph[key] = [x for x in imports if x.startswith(PREFIX)]
        labels, scope = [], []
        for line in src.splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            if line.startswith("end "):
                check(scope.pop() == line.split()[1], f)
            if decl := DECL.match(line):
                check(scope and scope[0] == "ExteriorRead", f)
                labels.append(".".join([*scope, decl.group(1)]))
        check(not scope, f)
        check(QUERY.findall(src) == labels and labels, f"report list: {f}")
        check(not re.search(r"\b(?:sorry|axiom|unsafe|implemented_by)\b|^\s*admit\b", src, re.M), f)
        names[key] = labels
        digests[key] = sha256(data).hexdigest()
        (out / "ExteriorRead" / f.name).write_bytes(data)
    public = sorted(y for ids in names.values() for y in ids)
    check(len(public) == len(set(public)) == 137 and len(graph) == 25, "catalog size")
    check(set(TopologicalSorter(graph).static_order()) == set(graph), "imports")
    used = {ENTRY}
    for key in reversed(tuple(TopologicalSorter(graph).static_order())):
        if key in used:
            used.update(graph[key])
    check(used == set(graph), "unreachable module")
    manifest = dict(analytic=refs, sources=digests, imports=graph, reports=names)
    (out / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(f"Local modules {len(graph)}, declarations {len(public)}, "
          f"manifest sha256 {fingerprint(manifest)}", flush=True)
    return graph, names, public


def environment(out):
    (out / "lean-toolchain").write_bytes((XU / "lean-toolchain").read_bytes())
    version = run(out, "lean", "--version")
    print(version, flush=True)
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    libs = []
    for spec in json.loads((XU / "lake-manifest.json").read_bytes())["packages"]:
        pkg = XU / ".lake" / "packages" / spec["name"]
        check(run(pkg, "git", "rev-parse", "HEAD") == spec["rev"], pkg)
        lib = pkg / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            for tag in ("ExteriorRead", "PublicCheck"):
                check(not (lib / tag).exists() and not (lib / (tag + ".olean")).exists(), lib)
            libs.append(str(lib.resolve()))
    return dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out), *libs]))


def parse(log, names):
    result = {}
    for line in re.sub(r"\n[ \t]+", " ", log).splitlines():
        m = REPORT.fullmatch(line)
        check(m, f"unexpected diagnostic: {line}")
        key, ax = m.groups()
        used = sorted(ax.split(", ")) if ax else []
        check(set(used) <= AXIOMS and len(set(used)) == len(used), line)
        check(key not in result, line)
        result[key] = used
    check(sorted(result) == sorted(names), f"report names {sorted(result)} vs {sorted(names)}")
    return result


def replay(out, graph, names, public, jobs):
    env = environment(out)
    (out / "reports").mkdir()

    def build(key, requested):
        target = Path(*key.split("."))
        log = run(out, "lean", "-j1", "--trust=0", "-DwarningAsError=true", "-o", target.with_suffix(".olean"),
                  target.with_suffix(".lean"), env=env)
        (out / "reports" / (key + ".log")).write_text(log + "\n")
        return parse(log, requested)

    ts = TopologicalSorter(graph)
    ts.prepare()
    seen, tasks = {}, {}
    with ThreadPoolExecutor(jobs) as pool:
        while ts.is_active():
            for n in ts.get_ready():
                tasks[pool.submit(build, n, names[n])] = n
            for f in wait(tasks, return_when=FIRST_COMPLETED).done:
                key = tasks.pop(f)
                seen.update(f.result())
                ts.done(key)
                print("checked", key, len(names[key]), flush=True)
    (out / "PublicCheck.lean").write_text(f"import {ENTRY}\n" + "".join(
        f"#print axioms {k}\n" for k in public))
    check(build("PublicCheck", public) == seen, "individual and public reports disagree")
    print(f"PASS {len(graph)} modules, {len(public)} individual and {len(seen)} joint "
          f"reports, sha256 {fingerprint(seen)}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, help="new output directory")
    p.add_argument("--sources-only", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    args = p.parse_args()
    check(args.jobs > 0, "jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="filtered-rows-") as tmp:
        out = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            out.mkdir()
        data = sources(out)
        if not args.sources_only:
            replay(out, *data, args.jobs)


if __name__ == "__main__":
    main()
