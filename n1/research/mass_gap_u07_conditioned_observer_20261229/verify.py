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
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parents[1]
XU = RESEARCH / "mass_gap_formal_20261227"
BASE = "ad7c7d4ac7a587278ebce5f56ebdf216b4cafb65"
RANK = RESEARCH / "mass_gap_u07_complete_source_rank_20261229"
OBS = RESEARCH / "overlap_adjoint_20261205" / "MovingObserver"
ADJ = RESEARCH / "overlap_adjoint_20261205"
EARLIER = RESEARCH / "mass_gap_u08_filtered_exterior_rows_20261229"
MIXED = RESEARCH / "mass_gap_d01_global_observer_joint_low_review_dec29"
PINS = [
    OBS, RANK, EARLIER,
    ADJ / "ObserverRank",
    RESEARCH / "post100_actual_physical_source23_20261230" / "D01"
    / "U08-1716-actual-odd-subset-direct-height-cells-and-two-extra-compressed-pair-source-dec30.md",
    RESEARCH / "mass_gap_actual_slow_dense_profile_and_protected_noise_occurrence_20261230" / "B1",
    MIXED / "D01-original-all-rank-joint-spectral-mixed-Lipschitz-concentration-dec28.md",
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
DONOR_HASH = "ec2a45de4dcbc94929fab31129952ec91e085b469ebfd387828aabdde76bb2d2"
ALL_REPORTS = 1533
ALL_MODULES = 272
PREFIX = "PairObserver."
ENTRY = PREFIX + "Recovery"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
DECL = re.compile(r"^(?:noncomputable )?(?:lemma|theorem|structure|def|abbrev) ([\w'.]+)", re.M)
QUERY = re.compile(r"^#print axioms ([\w.']+)$", re.M)
IMPORT = re.compile(r"^import ([\w.]+)$", re.M)


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, env=env, timeout=21600)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def fingerprint(data):
    return sha256(json.dumps(data, sort_keys=True, indent=2).encode() + b"\n").hexdigest()


def donors():
    _, _, inherited, _ = runpy.run_path(str(OBS / "verify.py"))["sources"]()
    for name in ("Capacity", "Condition"):
        data = (RANK / (name + ".lean")).read_bytes()
        inherited["VacuumRank." + name] = (data, set(QUERY.findall(data.decode())))
    use = {}
    todo = ["MovingTheorem", "VacuumRank.Condition"]
    while todo:
        key = todo.pop()
        if key in use:
            continue
        use[key] = inherited[key]
        for dep in IMPORT.findall(use[key][0].decode()):
            if not dep.startswith("Mathlib."):
                todo.append(dep)
    return use


def stage(out, modules):
    graph, names, digests = {}, {}, {}
    for key, (data, audits) in modules.items():
        src = data.decode()
        imports = IMPORT.findall(src)
        check(imports and all(x in modules or x.startswith("Mathlib.") for x in imports), key)
        check(len(imports) == len(re.findall(r"(?m)^import\b", src)), key)
        graph[key] = [x for x in imports if x in modules]
        names[key] = sorted(audits)
        check(names[key] and len(names[key]) == len(set(audits)), key)
        digests[key] = sha256(data).hexdigest()
        path = out.joinpath(*key.split(".")).with_suffix(".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
    check(set(TopologicalSorter(graph).static_order()) == set(graph), "bad closure")
    return graph, names, digests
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
    modules = donors()
    digests = {k: sha256(data).hexdigest() for k, (data, _) in modules.items()}
    check(fingerprint(digests) == DONOR_HASH, "donor closure changed")
    print(f"Imported {len(modules)} modules, {sum(len(v[1]) for v in modules.values())} reports",
          flush=True)
    for f in sorted(HERE.glob("*.lean")):
        key = PREFIX + f.stem
        check(f.is_file() and not f.is_symlink() and key not in modules, f)
        data = f.read_bytes()
        src = data.decode()
        labels = [PREFIX + label for label in DECL.findall(src)]
        check(QUERY.findall(src) == labels and labels, f"report list: {f}")
        check(len(labels) == len(set(labels)), key)
        check(not re.search(r"\b(?:sorry|axiom|unsafe|implemented_by)\b|^\s*admit\b", src, re.M), f)
        modules[key] = data, set(labels)
    graph, names, digests = stage(out, modules)
    public = sorted(y for ids in names.values() for y in ids)
    check(len(public) == len(set(public)) == ALL_REPORTS and len(graph) == ALL_MODULES,
          f"catalog size: {len(public)}, {len(set(public))}, {len(graph)}")
    used = {ENTRY}
    for key in reversed(tuple(TopologicalSorter(graph).static_order())):
        if key in used:
            used.update(graph[key])
    check(used == set(graph), sorted(set(graph) - used))
    manifest = dict(analytic=refs, sources=digests, imports=graph, reports=names)
    (out / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(f"Full catalog {len(graph)} modules, {len(public)} reports, "
          f"sha256 {fingerprint(manifest)}", flush=True)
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
            for tag in ("PairObserver", "VacuumRank", "MovingTheorem", "PublicCheck"):
                check(not (lib / tag).exists() and not (lib / (tag + ".olean")).exists(), lib)
            libs.append(str(lib.resolve()))
    return dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out), *libs]))


def parse(log, names, module):
    if module == "XuGap.ActualU2GWAlgebra":
        log = log.removeprefix("Try this: abel_nf\n")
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
        log = run(out, "lean", "-j1", "--trust=0", "-o", target.with_suffix(".olean"),
                  target.with_suffix(".lean"), env=env)
        (out / "reports" / (key + ".log")).write_text(log + "\n")
        return parse(log, requested, key)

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
    with tempfile.TemporaryDirectory(prefix="pairobserver-") as tmp:
        out = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            out.mkdir()
        data = sources(out)
        if not args.sources_only:
            replay(out, *data, args.jobs)


if __name__ == "__main__":
    main()
