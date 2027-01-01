"""Independent verification in Lean 4.19.0. See README.md for the inputs."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from inputs import RESEARCH, SOURCE
from replay import pinned_text, replay
from roster import difference

VALID = {"propext", "Classical.choice", "Quot.sound"}


def audit(name, expected, out):
    found = {n: sorted(x.strip() for x in a.split(",")) for n, a in
             re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", out, re.M)}
    found.update((n, []) for n in re.findall(r"^'([^']+)' does not depend on any axioms$", out, re.M))
    if (set(found) != set(expected) or any(set(a) - VALID for a in found.values())
            or "sorryAx" in out or "warning:" in out):
        raise ValueError(f"axiom check failed: {name}\n{out[-2000:]}")
    return found


def expose(src, stage):
    # Require a combined tree with sources next to the objects. Only the pinned
    # modules get symlinks in the empty stage, never an old packet object.
    modules = {}
    for p in sorted(src.rglob("*.lean")):
        m = ".".join(p.relative_to(src).with_suffix("").parts)
        if m.split(".")[0] in ("FixedWords", "ChargeSquare", "SlopeSelection", "LatticeSymm", "Joint", "Scope"):
            continue
        if m in modules or not p.with_suffix(".olean").is_file():
            raise ValueError(f"bad shared input {m}")
        modules[m] = sha256(p.read_bytes()).hexdigest()
        target = (stage / p.relative_to(src)).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        target.symlink_to(p.with_suffix(".olean"))
    stamp = sha256("".join(f"{m}\t{modules[m]}\n" for m in sorted(modules)).encode()).hexdigest()
    if len(modules) != 3065 or stamp != SOURCE:
        raise ValueError(f"wrong upstream sources {len(modules)} {stamp}")
    print(f"PASS {len(modules)} input modules {stamp}", flush=True)
    return set(modules)


def expose_selection(src, stage):
    # Fixed input from #2368, compiled against the very same 3,065 sources.
    folder = RESEARCH / "overlap_energy_selection_20261231"
    manifest = pinned_text(folder / "MODULES.sha256",
                           "c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5")
    entries = dict(row.split(maxsplit=1)[::-1] for row in manifest.splitlines())
    names = set()
    for key, expected in entries.items():
        path = src / key
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"selection build mismatch: {key}")
        if path.suffix == ".lean":
            if (folder / key).read_bytes() != path.read_bytes():
                raise ValueError(f"selection source changed: {key}")
            names.add("SlopeSelection." + path.stem)
        else:
            (stage / key).parent.mkdir(exist_ok=True)
            (stage / key).symlink_to(path)
    if len(names) != 53 or len(entries) != 106:
        raise ValueError("incomplete selection manifest")
    print(f"PASS {len(names)} selection source and object pairs", flush=True)
    return names


def expose_square(src, stage):
    # The same closure and the same 53 modules are used by the charge-square proof.
    folder = RESEARCH / "overlap_charge_square_20261231"
    manifest = pinned_text(folder / "MODULES.sha256",
                           "e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e")
    entries = dict(row.split(maxsplit=1)[::-1] for row in manifest.splitlines())
    names = set()
    for key, expected in entries.items():
        path = src / key
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"charge-square build mismatch: {key}")
        if path.suffix == ".lean":
            if (folder / key).read_bytes() != path.read_bytes():
                raise ValueError(f"charge-square source changed: {key}")
            names.add("ChargeSquare." + path.stem)
        else:
            (stage / key).parent.mkdir(exist_ok=True)
            (stage / key).symlink_to(path)
    if len(names) != 22 or len(entries) != 44:
        raise ValueError("incomplete charge-square manifest")
    print(f"PASS {len(names)} charge-square source and object pairs", flush=True)
    return names


def validate(args, stage):
    lean = Path(subprocess.check_output([args.lean, "--print-prefix"], text=True).strip()) / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise ValueError(version)
    print(version)
    project = RESEARCH / "mass_gap_formal_20261227"
    pinned_text(project / "lean-toolchain", "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea")
    lake = json.loads(pinned_text(project / "lake-manifest.json",
                                 "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"))
    libraries = [p.resolve() for t in lake["packages"]
                 if (p := project / ".lake/packages" / t["name"] / ".lake/build/lib/lean").is_dir()]
    modules = expose(args.objects.resolve(), stage)
    modules |= expose_selection(args.selection.resolve(), stage)
    modules |= expose_square(args.square.resolve(), stage)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libraries])), LEAN_NUM_THREADS="1")
    local, roots, deps = {}, {}, {}
    for src in sorted((HERE / "FixedWords").glob("*.lean")):
        module = "FixedWords." + src.stem
        data = src.read_text()
        dst = stage / "FixedWords" / src.name
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(src, dst)
        local[module] = dst.relative_to(stage)
        roots[module] = ["FixedWords." + n for n in re.findall(r"^theorem (\S+)", data, re.M)]
        deps[module] = set(re.findall(r"^import (\S+)", data, re.M)) - modules
    if set().union(*deps.values()) - local.keys():
        raise ValueError("unknown imports")
    count = sum(map(len, roots.values()))
    if (len(local), count) != (47, 89):
        raise ValueError("unexpected scope")

    def compile_one(name):
        path = local[name]
        command = [lean, "-j1", "--trust=0", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path]
        run = subprocess.run(command, cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        (stage / (name + ".log")).write_text(run.stdout)
        if run.returncode:
            raise ValueError(f"{name}\n{run.stdout[-3000:]}")
        return audit(name, roots[name], run.stdout)

    graph = TopologicalSorter(deps)
    graph.prepare()
    individual = {}
    with ThreadPoolExecutor(args.jobs) as pool:
        while graph.is_active():
            names = graph.get_ready()
            for name, report in zip(names, pool.map(compile_one, names)):
                individual.update(report)
                graph.done(name)
                print("checked", name, len(report), flush=True)
    if len(individual) != count:
        raise ValueError("duplicate theorem")
    joint = "".join(f"import {m}\n" for m in sorted(local))
    joint += "".join(f"#print axioms {n}\n" for n in sorted(individual))
    (stage / "Joint.lean").write_text(joint)
    shutil.copyfile(HERE / "Audit.lean.in", stage / "Scope.lean")
    local.update(Joint=Path("Joint.lean"), Scope=Path("Scope.lean"))
    roots.update(Joint=sorted(individual), Scope=[])
    if compile_one("Joint") != individual:
        raise ValueError("individual and joint axiom reports differ")
    print(f"PASS {count} individual and joint reports")
    compile_one("Scope")
    difference((stage / "Scope.log").read_text(), RESEARCH)
    (stage / "axioms.json").write_text(json.dumps(individual, sort_keys=True, indent=2) + "\n")
    print("axioms", sorted({x for a in individual.values() for x in a}), flush=True)
    replay(RESEARCH, lean, libraries, stage, modules | local.keys(), individual)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--objects", type=Path, required=True)
    cli.add_argument("--out", type=Path, help="new evidence directory")
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--selection", type=Path, required=True, help="verified #2368 source and object tree")
    cli.add_argument("--square", type=Path, required=True, help="verified #2414 source and object tree")
    cli.add_argument("--jobs", type=int, default=2)
    opt = cli.parse_args()
    if opt.out:
        opt.out.mkdir(parents=True, exist_ok=False)
        validate(opt, opt.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="words-replay-") as tmp:
            validate(opt, Path(tmp).resolve())
