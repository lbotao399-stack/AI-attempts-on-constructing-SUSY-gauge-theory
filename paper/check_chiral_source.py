#!/usr/bin/env python3
"""Rebuild the original SU(5) foundations and check them in two kernels.

  python3 -I -B paper/check_chiral_source.py DIRECTORY EXPORTER_SOURCE CHECKER

Use the three locations from verification.md. Only pinned package builds are
shared with the adjoint project. No ported YM or Paper modules are loaded
by the original proofs. --compare runs a separate process after both checks.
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
from check_release import AXIOMS, LEAN_COMMIT, import_graph, manifest, sha

# The dependencies of the last file include the phase construction.
ENTRIES = ("YM.CF.Matter.Mass", "YM.CF.Lattice.Bare", "YM.CF.Reflect.Park")
REQUIRED = {
    "YM.CF.SU.no_mass", "YM.CF.ExTwo.quad_gen", "YM.CF.ExTwo.cubic_gen",
    "YM.CF.SU.Pair.full_laws", "YM.CF.SU.Pair.full_cong",
    "YM.CF.WilsonFrame.gap", "YM.CF.WilsonFrame.gw", "YM.CF.Lat.locality",
    "YM.CF.Lat.periodic_K", "YM.CF.Phase.orbit",
    "YM.CF.RP.crossing_nonnegative", "YM.CF.RP.covered", "YM.CF.RP.regulated",
}


def lean(directory, env, *args):
    result = subprocess.run(["lean", *args], cwd=directory, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    bad = ("PANIC", "declaration uses `sorry`", "uncaught exception")
    if result.returncode or any(x in result.stdout for x in bad):
        raise SystemExit(f"Lean failure for {args[:3]}:\n{result.stdout[-6000:]}")
    return result.stdout


def inputs(root):
    original = root / "upstream"
    pin = json.loads((HERE.parent / "formal/upstream.json").read_bytes())
    sources = manifest(original, pin["commit"])
    require((original / "lean-toolchain").read_text().strip() == pin["lean"], "wrong Lean pin")
    env = dict(os.environ, ELAN_HOME=str(root / "elan"), ELAN_TOOLCHAIN=pin["lean"],
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "1"), LEAN_ABORT_ON_PANIC="1")
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(k, None)
    modules, graph = import_graph(original, sources, env)
    order = []
    seen = set()

    def add(path):
        if path in seen:
            return
        seen.add(path)
        for dep in sorted(graph[path]):
            add(dep)
        order.append(path)

    for entry in ENTRIES:
        add(modules[entry])
    require(len(order) == 167 and all(p.startswith("YM/") for p in order), "source closure changed")
    for group in ("Matter", "Operator", "Lattice", "Cubes", "Fock", "Phase", "Reflect"):
        require(all(p in seen for p in sources if p.startswith(f"YM/CF/{group}/")),
                f"incomplete coverage of {group}")
    deps = []
    lock = json.loads((original / "lake-manifest.json").read_bytes())
    for p in reversed(lock["packages"]):
        package = root / "project/.lake/packages" / p["name"]
        pinned(package, p["rev"])
        folder = package / ".lake/build/lib/lean"
        require(not (folder / "YM").exists() and not (folder / "Paper").exists(),
                f"unexpected project modules in {folder}")
        if folder.is_dir():
            deps.append(folder)
    require(any(p["name"] == "mathlib" and p["rev"] == pin["mathlib"] for p in lock["packages"]),
            "wrong Mathlib")
    return env, deps, {f: sources[f] for f in order}


def build(base, original, env, files):
    require(lean(base, env, "--githash").strip() == LEAN_COMMIT, "unexpected compiler")
    for index, (path, digest) in enumerate(files.items(), 1):
        dst = base / path
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((original / path).read_bytes())
        require(sha(dst.read_bytes()) == digest, f"source changed: {path}")
        lean(base, env, "-j1", "--trust=0", "-DautoImplicit=false", "-o",
             dst.with_suffix(".olean"), dst)
        print(f"Built {index}/{len(files)} {path}", flush=True)


def names(base, env, files):
    modules = sorted(f[:-5].replace("/", ".") for f in files)
    report = lean(base, env, "--run", HERE / "ProofNames.lean", *modules).splitlines()
    require([x[7:] for x in report if x.startswith("MODULE ")] == modules, "wrong module list")
    keys = sorted(x[8:] for x in report if x.startswith("THEOREM "))
    copies = [x[7:] for x in report if x.startswith("REPEAT ")]
    for copy in copies:
        print(f"Repeated identical generated theorem {copy}", flush=True)
    goals = [tuple(k.split(":")) for k in keys]
    found = {n for _, n in goals}
    require(len(goals) == len(found), "duplicate canonical theorem")
    require(REQUIRED <= found, f"missing roots: {REQUIRED-found}")
    require({m for m, _ in goals} == set(modules), "unexpected project source")
    require(all(k.split(":")[1] in found for k in copies), "repeated theorem lacks a root")
    digest = sha(("\n".join(keys) + "\n").encode())
    require(len(keys) == 2659 and len(copies) == 3 and
            digest == "866ee767d65fa30832fb3033dd0f354c78415bbae08c6561287e639f22413ff8",
            f"theorem list changed: {len(keys)}, {len(copies)} copies, {digest}")
    print(f"Public theorem declarations {len(keys)}, list SHA-256 {digest}", flush=True)
    return goals


def replay(base, env, goals, files):
    modules = {f[:-5].replace("/", ".") for f in files}
    keys = [f"{m}:{n}" for m, n in goals]
    lines = lean(base, env, "--run", HERE / "Replay.lean", *keys).splitlines()
    declared = {x[7:] for x in lines if x.startswith("MODULE YM.")}
    require(declared == modules and not any(x.startswith("MODULE Paper.") for x in lines),
            "unexpected project dependencies")
    require("CLOSURE 63800 declarations in 2042 modules" in lines, "changed proof closure")
    require([x[6:] for x in lines if x.startswith("CHECK ")] == keys, "incomplete replay")
    require({x[6:] for x in lines if x.startswith("AXIOM ")} == set(AXIOMS), "wrong axioms")
    require(lines[-1] == f"PASS {len(goals)} roots replayed from an empty Lean environment",
            "missing kernel verdict")
    print(f"Project modules in proof terms {len(declared)}", flush=True)
    print("\n".join(x for x in lines if x.startswith(("AXIOM ", "CLOSURE ", "PASS "))), flush=True)


def export(base, env, goals, source, binary, original):
    pinned(source, EXPORTER)
    require((source / "lean-toolchain").read_bytes().strip() ==
            (original / "lean-toolchain").read_bytes().strip(), "wrong exporter toolchain")
    build_env = dict(env)
    build_env.pop("LEAN_PATH")
    subprocess.run(["lake", "build", "lean4export"], cwd=source, env=build_env, check=True)
    pinned(source, EXPORTER)
    tool = source / ".lake/build/bin/lean4export"
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        verify_export(work, checker(binary, work), goals, [tool], base, env)


def run(root, source, binary, compare_port=False):
    env, deps, files = inputs(root)
    original = root / "upstream"
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        base = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [base, *deps]))
        build(base, original, env, files)
        goals = names(base, env, files)
        replay(base, env, goals, files)
        export(base, env, goals, source, binary, original)
        if compare_port:
            from compare import compare
            compare(root, base, files)
        print("PASS the selected original SU(5) modules only. No continuum theorem was checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("directory", "exporter", "checker"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--compare", action="store_true",
                        help="after both replays compare the adjoint proof terms to these objects")
    a = parser.parse_args()
    run(a.directory.resolve(), a.exporter.resolve(), a.checker.resolve(), a.compare)
