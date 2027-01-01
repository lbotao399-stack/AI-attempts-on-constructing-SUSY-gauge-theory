"""Compile and replay the four IndexRoot applications after verify.py."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import HERE, RESEARCH, audit, pinned_text, replay


def inputs(first, stage):
    expected = {p: h for h, p in (line.split() for line in
                                   (HERE / "MODULES.sha256").read_text().splitlines())}
    if len(expected) != 74:
        raise ValueError("incomplete LevelFlow manifest")
    for name, digest in expected.items():
        if sha256((first / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"LevelFlow input mismatch {name}")
        if name.endswith(".lean"):
            pinned_text(HERE / name, digest)
    modules = set()
    for path in first.rglob("*.olean"):
        name = path.relative_to(first)
        if not path.is_symlink() and name.parts[0] != "LevelFlow":
            continue
        if name.parts[0] == "LevelFlow" and str(name) not in expected:
            raise ValueError(f"unlocked LevelFlow input {name}")
        target = stage / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(path.resolve(strict=True))
        modules.add(".".join(name.with_suffix("").parts))
    if len(modules) != 4746:
        raise ValueError(f"input count {len(modules)}")
    return modules


def run(lean, cwd, source, target, env):
    process = subprocess.run([lean, "-j1", "--trust=0", "-DwarningAsError=true", "-o",
                              target, source], cwd=cwd, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if process.returncode:
        raise ValueError(process.stdout)
    return process.stdout


def apply(lean, first, index, stage):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise ValueError(version)
    print(version)
    stage.mkdir(parents=True, exist_ok=False)
    modules = inputs(first, stage)
    manifest = RESEARCH / "mass_gap_formal_20261227/lake-manifest.json"
    lake = json.loads(pinned_text(manifest, "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"))
    libraries = [p.resolve() for t in lake["packages"]
                 if (p := manifest.parent / ".lake/packages" / t["name"] / ".lake/build/lib/lean").is_dir()]
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libraries])), LEAN_NUM_THREADS="1")
    text = pinned_text(HERE / "INDEX.sha256", "d636ae52522aa0721fe4f513a55a098aa41ccb343a52f266d9370eee99e13a43")
    locks = {p: h for h, p in (line.split() for line in text.splitlines())}
    root = RESEARCH / "lattice_gap_index_root_20270101"
    (stage / "IndexRoot").mkdir()
    for m in ("Clause", "Inputs", "Final"):
        src, obj = f"IndexRoot/{m}.lean", f"IndexRoot/{m}.olean"
        data = pinned_text(root / src, locks[src])
        if index is None:
            (stage / src).write_text(data)
            run(lean, stage, src, obj, env)
        else:
            pinned_text(index / src, locks[src])
            (stage / obj).symlink_to(index / obj)
        if sha256((stage / obj).read_bytes()).hexdigest() != locks[obj]:
            raise ValueError(f"IndexRoot object mismatch {m}")
        modules.add(f"IndexRoot.{m}")
    print("PASS 4746 inputs from the verified tree plus three pinned IndexRoot modules")
    src, obj = "LevelRoot/Apply.lean", "LevelRoot/Apply.olean"
    (stage / "LevelRoot").mkdir()
    data = (HERE / src).read_text()
    (stage / src).write_text(data)
    out = run(lean, stage, src, obj, env)
    (stage / "Apply.log").write_text(out)
    roots = ["LevelRoot." + x for x in re.findall(r"^theorem (\S+)", data, re.M)]
    if len(set(roots)) != 7:
        raise ValueError(roots)
    report = audit(src, roots, out)
    print(out, end="")
    modules.add("LevelRoot.Apply")
    print(f"application object {sha256((stage / obj).read_bytes()).hexdigest()}", flush=True)
    replay(RESEARCH, lean, libraries, stage, modules, report, application=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--run", type=Path, required=True, help="output of verify.py")
    parser.add_argument("--index-root", type=Path, help="optional #2823 source and object tree")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    apply(args.lean.resolve(), args.run.resolve(),
          args.index_root.resolve() if args.index_root else None, args.out.resolve())
