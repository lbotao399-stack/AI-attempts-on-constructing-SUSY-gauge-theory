"""Stage the finite dependencies beside a checked LatticeCharacter build."""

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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LOCK = "1de7f457026e069952606b68f906a41e149a3949e9281f25277a9715e2b28943"


def check(path, digest):
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"input changed: {path}")


def prepare(opt):
    table = HERE / "FINITE.tsv"
    check(table, LOCK)
    lean = opt.lean.resolve()
    if "6caaee842e94" not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("expected the project Lean 4.19.0")
    base, out = opt.base.resolve(), opt.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    original = set()
    for p in sorted(base.rglob("*.olean")):
        key = p.relative_to(base)
        if key.as_posix() in ("Scope.olean", "Joint.olean"):
            continue
        original.add(".".join(key.with_suffix("").parts))
        dst = out / key
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.symlink_to(p.resolve(strict=True))
    if len(original) != 3870:
        raise ValueError(f"expected the first #2780 build, got {len(original)} modules")
    hashes, deps = {}, {}
    for row in table.read_text().splitlines():
        name, src, obj, f = row.split("\t")
        if name in original or name in hashes:
            raise ValueError(f"duplicate module {name}")
        path = ROOT / f
        check(path, src)
        key = Path(name.replace(".", "/") + ".lean")
        (out / key).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, out / key)
        hashes[name] = obj
        deps[name] = {n for n in re.findall(r"^import\s+([\w.]+)", path.read_text(), re.M)
                      if not n.startswith(("Mathlib", "Lean", "Std", "Batteries", "Aesop"))}
    boundary = set().union(*deps.values()) - hashes.keys()
    if len(hashes) != 465 or not boundary <= original:
        raise ValueError(f"wrong finite inputs {len(hashes)}, {boundary - original}")
    print("PASS", len(hashes), "sources,", len(boundary), "shared parents", flush=True)
    project = HERE.parent / "mass_gap_formal_20261227"
    packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
    libs = [p.resolve() for it in packages
            if (p := project / ".lake/packages" / it["name"] / ".lake/build/lib/lean").is_dir()]
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [out, *libs])), LEAN_NUM_THREADS="1")

    def build(name):
        key = Path(name.replace(".", "/") + ".olean")
        if opt.cache and (opt.cache / key).is_file():
            (out / key).symlink_to((opt.cache / key).resolve(strict=True))
            reused = True
        else:
            cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true", "-o", key, key.with_suffix(".lean")]
            with (out / (name + ".log")).open("w") as log:
                subprocess.run(cmd, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
            reused = False
        check(out / key, hashes[name])
        return reused

    order = TopologicalSorter({m: parents - original for m, parents in deps.items()})
    order.prepare()
    reused = 0
    with ThreadPoolExecutor(max_workers=opt.jobs) as workers:
        while order.is_active():
            layer = sorted(order.get_ready())
            reused += sum(workers.map(build, layer))
            order.done(*layer)
    print(f"PASS {len(hashes)} finite objects, {reused} reused, {len(hashes) - reused} built")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--base", type=Path, required=True)
    cli.add_argument("--lean", type=Path, required=True, help="direct Lean executable")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--cache", type=Path)
    cli.add_argument("--jobs", type=int, default=1)
    prepare(cli.parse_args())
