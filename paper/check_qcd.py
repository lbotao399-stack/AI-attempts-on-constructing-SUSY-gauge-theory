#!/usr/bin/env python3
"""Verify the November QCD inputs. Optionally replay the mass fit in two kernels.

  python3 -I -B paper/check_qcd.py QCD
  python3 -I -B paper/check_qcd.py QCD DIRECTORY EXPORTER_SOURCE CHECKER

Use the repository, commit and tools in qcd.md. The first command only
reads the manifests and the Lean import headers. Never build Challenge.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_export import EXPORTER, checker, verify_export
from check_november import pinned, require
from check_release import closure, import_graph, sha

COMMIT = "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"
REFERENCE = "6a98f62012d4b760e7ef10a72ed05de8539dbcc5859a5a7567654186de635b5f"
SUBMISSION = "8f0c453cf4c389821a15f8151657bedb2999b8e9fdc54af43d872eb2b4b876ba"
SOURCES = ("YM.MassiveCompletion.SixFit", "YM.MassiveCompletion.PCACReadout")
ROOTS = {
    SOURCES[0]: ("YM.MassiveCompletion.SixFit.Squares",
                 "exact_fit fit unique near"),
    SOURCES[1]: ("YM.Massive.PCAC.Readout",
                 "pairRead_symm fit_unique estimate_error positive_injective relative_ratio "
                 "accumulate fit_limit_of_relative_defects fit_limit_of_accumulated_defects"),
}


def inventory(base, manifest, digest):
    data = manifest.read_bytes()
    require(sha(data) == digest, f"wrong manifest: {manifest}")
    entries = {}
    for line in data.decode().splitlines():
        sig, name = line.split("  ")
        path = base / name
        require(name not in entries and path.resolve() == path and path.is_relative_to(base)
                and sha(path.read_bytes()) == sig, f"invalid or changed input: {name}")
        entries[name] = sig
    paths = {p for p in base.rglob("*") if p.is_file()} - {manifest}
    require(paths == {base / name for name in entries}, f"inventory differs: {base}")
    return entries


def archive(base, env):
    pinned(base, COMMIT)
    comp = base / "comparator"
    frozen = comp / "frozen"
    proof = base / "proof"
    ref = inventory(frozen, frozen / "reference.sha256", REFERENCE)
    sub = inventory(proof, comp / "submission-inputs.sha256", SUBMISSION)
    common = {n.removeprefix("reference/"): v for n, v in ref.items() if n.startswith("reference/")}
    require(len(ref) == 222 and len(sub) == 7597 and len(common) == 220 and
            common.items() <= sub.items(), "reference and submission differ")
    require(sha((comp / "Solution.lean").read_bytes()) ==
            "f16b71904e9704874501692dfa36c4b29333278ae970c6af951f6f5f908b893f", "changed import")
    cfg = json.loads((frozen / "comparator.json").read_text())
    require(cfg["theorem_names"] == ["YM.Massive.interacting_six"] and
            cfg["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"] and
            cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution",
            "different challenge")
    print(f"PASS {len(ref)} reference and {len(sub)} submitted inputs, {len(common)} identical", flush=True)
    _, edges = import_graph(proof, (n for n in sub if n.endswith(".lean")), env)
    target = closure(edges, "YM/Massive/Target/Statement.lean")
    result = closure(edges, "YM/Plata/Massive.lean")
    small = closure(edges, "YM/MassiveCompletion/PCACReadout.lean")
    require(target == {n for n in common if n.endswith(".lean")} and result == edges.keys(),
            "reference or submitted import closure differs")
    require(small == {n.replace(".", "/")+".lean" for n in SOURCES}, "mass fit imports changed")
    require("Challenge.lean" not in result and "YM/Affina/Fit.lean" in result, "wrong proof graph")
    print(f"PASS {len(target)} target and {len(result)} solution modules. "
          f"The mass fit uses {len(small)} project modules.", flush=True)
    return sub


def replay(base, root, source, binary, env, manifest):
    proof = base / "proof"
    lock = json.loads((proof / "lake-manifest.json").read_text())
    packages = root / "project/.lake/packages"
    deps = []
    for p in reversed(lock["packages"]):
        package = packages / p["name"]
        pinned(package, p["rev"])
        folder = package / ".lake/build/lib/lean"
        require(not (folder / "YM").exists(), f"unexpected YM module path in {folder}")
        if folder.is_dir():
            deps.append(folder)
    pinned(source, EXPORTER)
    require((source / "lean-toolchain").read_bytes().strip() == (proof / "lean-toolchain").read_bytes().strip(),
            "exporter and QCD toolchains differ")
    subprocess.run(["lake", "build", "lean4export"], cwd=source, env=env, check=True)
    pinned(source, EXPORTER)
    exporter = source / ".lake/build/bin/lean4export"
    with tempfile.TemporaryDirectory(dir=root) as directory:
        work = Path(directory)
        check = checker(binary, work)
        # Keep all YM modules except the selected QCD pair off the search path.
        clean = dict(env, LEAN_PATH=os.pathsep.join(map(str, [work, *deps])))
        for m in (*SOURCES, "QcdFit"):
            rel = m.replace(".", "/") + ".lean"
            dst = work / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            if m == "QcdFit":
                dst.write_bytes((HERE / rel).read_bytes())
            else:
                dst.write_bytes((proof / rel).read_bytes())
                require(sha(dst.read_bytes()) == manifest[rel], f"changed source: {m}")
            result = subprocess.run(["lean", "--trust=0", "-DautoImplicit=false", "-o",
                                     dst.with_suffix(".olean"), dst], cwd=work, env=clean,
                                    check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not any(x in result.stdout for x in ("PANIC", "sorry", "uncaught exception")),
                    result.stdout[-2000:])
            print("Built", m, flush=True)
        goals = [(m, f"{ns}.{n}") for m, (ns, names) in ROOTS.items() for n in names.split()]
        print("Source results:", len(goals), flush=True)
        goals.extend(("QcdFit", "QcdFit." + n) for n in
                     ("stability", "ratios", "loss", "calibration", "one_flavor"))
        keys = [f"{m}:{n}" for m, n in goals]
        result = subprocess.run(["lean", "--run", HERE / "Replay.lean", *keys],
                                cwd=work, env=clean, text=True, check=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = result.stdout.splitlines()
        require([x[6:] for x in lines if x.startswith("CHECK ")] == keys and
                {x[7:] for x in lines if x.startswith("MODULE YM.")} == set(SOURCES) and
                "MODULE QcdFit" in lines and
                lines[-1] == f"PASS {len(keys)} roots replayed from an empty Lean environment" and
                "PANIC" not in result.stdout, "incomplete replay")
        print("\n".join(x for x in lines if not x.startswith("MODULE ")), flush=True)
        verify_export(work, check, goals, [exporter], work, clean)
        print("PASS selected mass-fit proofs only. No claim about interacting_six.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qcd", type=Path)
    parser.add_argument("tools", type=Path, nargs="*", metavar="PATH")
    a = parser.parse_args()
    if len(a.tools) not in (0, 3):
        parser.error("give all three paths DIRECTORY EXPORTER_SOURCE CHECKER, or none")
    base = a.qcd.resolve()
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("THREADS", "1"), LEAN_ABORT_ON_PANIC="1")
    if a.tools:
        root, source, binary = (p.resolve() for p in a.tools)
        env.update(ELAN_HOME=str(root / "elan"), PATH=f"{root / 'elan/bin'}:{env['PATH']}")
    manifest = archive(base, env)
    if a.tools:
        replay(base, root, source, binary, env, manifest)
