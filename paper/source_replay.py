"""Isolated compilation, proof discovery and replay of unmodified November modules.

Archive checks and the expected lists of theorems belong to the two drivers.
This module puts only the fresh build and pinned packages on the Lean path.
"""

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
from check_release import AXIOMS, LEAN_COMMIT, sha


def lean(directory, env, *args):
    result = subprocess.run(["lean", *args], cwd=directory, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    bad = ("PANIC", "declaration uses `sorry`", "uncaught exception")
    if result.returncode or any(x in result.stdout for x in bad):
        raise SystemExit(f"Lean failure for {args[:3]}:\n{result.stdout[-6000:]}")
    return result.stdout


def environment(root, original):
    pin = json.loads((HERE.parent / "formal/upstream.json").read_bytes())
    require((original / "lean-toolchain").read_text().strip() == pin["lean"], "wrong Lean pin")
    env = dict(os.environ, ELAN_HOME=str(root / "elan"), ELAN_TOOLCHAIN=pin["lean"],
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "1"), LEAN_ABORT_ON_PANIC="1")
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(k, None)
    return env


def isolated(base, root, original, env):
    pin = json.loads((HERE.parent / "formal/upstream.json").read_bytes())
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
    return dict(env, LEAN_PATH=os.pathsep.join(map(str, [base, *deps])))


def ordered(sources, graph, entries):
    """Include all transitive local imports. Refuse challenge or solution wrappers."""
    order = []
    seen = set()

    def add(path):
        if path in seen:
            return
        seen.add(path)
        for dep in sorted(graph[path]):
            add(dep)
        order.append(path)

    for path in entries:
        add(path)
    require(order and all(p.startswith("YM/") for p in order), "unexpected source closure")
    return {f: sources[f] for f in order}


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


def names(base, env, files, required, expected, *, no_theorems=frozenset(), supplements=()):
    """Check canonical theorem names and every repeated generated proof."""
    modules = sorted(f[:-5].replace("/", ".") for f in files)
    direct = sorted((set(modules) - no_theorems) | {m for m, _ in supplements})
    args = modules if direct == modules else [*direct, "--", *modules]
    report = lean(base, env, "--run", HERE / "ProofNames.lean", *args).splitlines()
    require([x[7:] for x in report if x.startswith("MODULE ")] == modules, "wrong module list")
    keys = sorted(x[8:] for x in report if x.startswith("THEOREM "))
    copies = [x[7:] for x in report if x.startswith("REPEAT ")]
    for copy in copies:
        print(f"Repeated identical generated theorem {copy}", flush=True)
    goals = [tuple(k.split(":")) for k in keys]
    found = {n for _, n in goals}
    require(len(goals) == len(found), "duplicate canonical theorem")
    require(required <= found, f"missing roots: {required-found}")
    require(no_theorems <= set(modules) and {m for m, _ in goals} == set(modules) - no_theorems,
            "unexpected theorem-producing modules")
    require(all(k.split(":")[1] in found for k in copies), "repeated theorem lacks a root")
    digest = sha(("\n".join(keys) + "\n").encode())
    require((len(keys), len(copies), digest) == expected,
            f"theorem list changed: {len(keys)}, {len(copies)} copies, {digest}")
    print(f"Public theorem declarations {len(keys)}, list SHA-256 {digest}", flush=True)
    return goals + list(supplements)


def replay(base, env, goals, files, declarations, size):
    modules = {f[:-5].replace("/", ".") for f in files}
    keys = [f"{m}:{n}" for m, n in goals]
    lines = lean(base, env, "--run", HERE / "Replay.lean", *keys).splitlines()
    declared = {x[7:] for x in lines if x.startswith("MODULE YM.")}
    require(declared == modules and not any(x.startswith("MODULE Paper.") for x in lines) and
            {m for m, _ in goals} <= {x[7:] for x in lines if x.startswith("MODULE ")},
            "unexpected project dependencies")
    require(f"CLOSURE {declarations} declarations in {size} modules" in lines,
            "changed proof closure")
    require([x[6:] for x in lines if x.startswith("CHECK ")] == keys, "incomplete replay")
    require({x[6:] for x in lines if x.startswith("AXIOM ")} == set(AXIOMS), "wrong axioms")
    require(lines[-1] == f"PASS {len(goals)} roots replayed from an empty Lean environment",
            "missing kernel verdict")
    print(f"YM modules in proof terms {len(declared)}", flush=True)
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
