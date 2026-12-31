"""Rebuild the 133 local-trial inputs from their public sources, or verify an existing build."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / "mass_gap_formal_20261227"


def require(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"input changed: {path}")
    return data


def prepare():
    data = require(HERE / "TRIAL.tsv", "4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463")
    files, imports = {}, {}
    for row in data.decode().splitlines():
        name, src, obj, path = row.split()
        text = require(HERE.parents[2] / path, src)
        files[name] = (text, obj)
        imports[name] = {m for line in re.findall(r"^import (.+)", text.decode(), re.M)
                         for m in line.split() if m.split(".")[0] != "Mathlib"}
    if len(files) != 133 or set().union(*imports.values()) - files.keys():
        raise ValueError("trial input list is incomplete")
    if sum(map(len, imports.values())) != 185:
        raise ValueError("unexpected project import count")
    return files, imports


def build(args):
    files, imports = prepare()
    if args.out is None and args.reuse is None:
        print("PASS 133 original files and 185 project imports")
        return
    if args.reuse is not None:
        for name, (text, obj) in files.items():
            base = args.reuse / name.replace(".", "/")
            require(base.with_suffix(".lean"), sha256(text).hexdigest())
            require(base.with_suffix(".olean"), obj)
        print("PASS 133 existing source and object pairs")
        return

    stage = args.out.resolve()
    stage.mkdir(parents=True, exist_ok=False)
    for name, (text, _) in files.items():
        target = stage / (name.replace(".", "/") + ".lean")
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(text)
    lean = Path(subprocess.check_output([args.lean, "--print-prefix"], text=True).strip()) / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise ValueError(version)
    manifest = json.loads(require(PROJECT / "lake-manifest.json",
                                  "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"))
    libraries = [p.resolve() for t in manifest["packages"]
                 if (p := PROJECT / ".lake/packages" / t["name"] / ".lake/build/lib/lean").is_dir()]
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libraries])), LEAN_NUM_THREADS="1")

    def compile_one(name):
        file = name.replace(".", "/")
        command = [lean, "-j1", "--trust=0"]
        if name.startswith("FittedCoupling."):
            command.append("-DwarningAsError=true")
        out = subprocess.run([*command, "-o", file + ".olean", file + ".lean"], env=env,
                             cwd=stage, capture_output=True, text=True)
        if out.returncode:
            raise ValueError(f"{name}\n{out.stdout[-2000:]}\n{out.stderr[-2000:]}")
        require(stage / (file + ".olean"), files[name][1])
        return name

    graph = TopologicalSorter(imports)
    graph.prepare()
    with ThreadPoolExecutor(args.jobs) as workers:
        while graph.is_active():
            for name in workers.map(compile_one, graph.get_ready()):
                graph.done(name)
                print(name, flush=True)
    print("PASS 133 source and object pairs")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--out", type=Path, help="fresh source and object directory")
    group.add_argument("--reuse", type=Path, help="check an existing tree")
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--jobs", type=int, default=2)
    build(cli.parse_args())
