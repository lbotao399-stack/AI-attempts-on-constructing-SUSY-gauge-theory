"""Replay the frozen operator graph and all supplemental strict spin modules.

Output is a single import tree. The original XuGap.lean remains the import of
the physical-field graph. Its larger successor is checked separately in the
same environment. Only trusted local outputs of the frozen parent are admissible
with --fields. Omit the flag to build every dependency from source.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
PACKAGE = "n1/research/mass_gap_formal_20261227"
SPIN = "ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8"
TRANSFER = "03b11175347e48548a4370d8c6b165182f017add"
DRIVER = "c63d08c0a32a560c346ebdd4ab05852faf5f53d279479481616e3a858ece2d1a"
OP_AUDIT = "c896ec86fa2eda77b8e234b18170ee89f9813008ca5711c3c3e1a11248d78bed"
OP_INPUTS = "94362b88b11aa835d859ebaecb173d5d79f716aca62956ef2696a95755ddd136"
EVIDENCE = "61d64abbf9d82f884130be7b2d198abce9f793ab9968f2db6d86ec52c818f47e"
UMBRELLA = "6088e83ff0a13bbf0741d66294b42bf53682a6214fb23a7746f04231fb1ed1ed"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(test, why):
    if not test:
        raise ValueError(str(why))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def json_read(path):
    return json.loads(path.read_bytes())


def save(path, item):
    path.write_text(json.dumps(item, sort_keys=True, indent=2) + "\n")


def rel(k):
    return Path(*k.split(".")).with_suffix(".olean")


def archive(dest, revision, *paths):
    data = subprocess.check_output(
        ["git", "archive", "--format=tar", revision, "--", *paths], cwd=REPO)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as files:
        files.extractall(dest, filter="data")


def parent(out):
    path = (HERE.parent / "OperatorTransfer").relative_to(REPO)
    # The frozen verifier runs git archive from its own tree. Give it
    # local read access to the Git objects, independent of current sources.
    fixed = out / "fixed"
    subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout",
                    "--no-tags", "--single-branch", str(REPO), str(fixed)], check=True)
    archive(fixed, TRANSFER, str(path))
    driver = fixed / path / "verify_transfer.py"
    check(sha(driver) == DRIVER, "operator driver")
    return runpy.run_path(str(driver))


def checked_code(v, tools, file):
    code = v["CLEAN"](file.read_text())
    check(not v["CORE"]["FORBIDDEN_TOKENS"].search(code), file)
    check(not v["EXTRA"].search(re.sub(r"#print\s+axioms", "", code)), file)
    imports = tools["IMP"].findall(code)
    check(len(imports) == len(re.findall(r"(?m)^[ \t]*import\b", code)) and
          len(set(imports)) == len(imports), f"imports {file}")
    return code, imports


def context(keys, root):
    lean = shutil.which("lean")
    check(lean, "Lean not found")
    version = subprocess.check_output([lean, "--version"], cwd=root, text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94" in version, version)
    dirs = []
    forbidden = {key.split(".")[0] for key in keys} | {"AllOperatorTransfer", "AllUnified"}
    for entry in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if entry:
            d = Path(entry).resolve()
            check(not any((d / n).exists() or (d / (n + ".olean")).exists()
                          for n in forbidden), f"unexpected project objects in {d}")
            dirs.append(d)
    return lean, version, dirs


def compile_one(lean, roots, root, out, k, src, base):
    obj = out / rel(k)
    obj.parent.mkdir(exist_ok=True, parents=True)
    check(not obj.exists() and not obj.is_symlink(), obj)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1")
    log = out / (k + ".log")
    run = subprocess.run(
        [lean, "-j1", "--trust=0", "-R", str(base), "-o", str(obj), str(src)],
        cwd=root, env=env, capture_output=True, text=True, timeout=2400)
    log.write_text(run.stdout + run.stderr)
    check(run.returncode == 0 and not run.stderr and obj.is_file(),
          f"{k} exit {run.returncode}\n{log.read_text()[-2000:]}")
    return run.stdout.strip(), sha(log)


def replay(graph, jobs, build):
    order = list(graphlib.TopologicalSorter(graph).static_order())
    check(set(order) == graph.keys(), "missing dependency")
    depth = dict.fromkeys(order, 0)
    for k in reversed(order):
        for dep in graph[k]:
            depth[dep] = max(depth[dep], depth[k] + 1)
    done, active, pending = {}, {}, set(graph)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while active or pending:
            ready = sorted((k for k in pending if graph[k] <= done.keys()),
                           key=lambda k: (-depth[k], k))
            for k in ready[:jobs-len(active)]:
                active[pool.submit(build, k)] = k
                pending.remove(k)
            check(active, "stalled proof graph")
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                k = active.pop(future)
                done[k] = future.result()
                print(len(done), k, len(done[k][2]), flush=True)
    return done


def plan(out, transfer):
    scratch = out / "source"
    scratch.mkdir()
    root, _, tools, v, info = transfer["parent"](scratch)
    _, _, op = transfer["sources"](scratch, tools, v, info)
    check(sha(scratch / "inputs.json") == OP_INPUTS, "operator graph")
    check(v["CORE"]["ALLOWED_AXIOMS"] == AXIOMS, "axiom policy")
    archive(out / "spin", SPIN, PACKAGE + "/XuGap", PACKAGE + "/XuGap.lean",
            PACKAGE + "/evidence.json", PACKAGE + "/lean-toolchain",
            PACKAGE + "/lake-manifest.json")
    spin = out / "spin" / PACKAGE
    check(sha(spin / "evidence.json") == EVIDENCE and sha(spin / "XuGap.lean") == UMBRELLA,
          "spin source pins")
    for f in ("lean-toolchain", "lake-manifest.json"):
        check(sha(spin / f) == sha(root / f), f)
    pins = json_read(spin / "evidence.json")["modules"]
    old = json_read(root / "evidence.json")["modules"]
    check(len(pins) == 918 and len(old) == 374 and old.items() <= pins.items(), "shared pins")
    check({p.stem for p in (spin / "XuGap").glob("*.lean")} ==
          {k[6:] for k in pins if k.startswith("XuGap.")}, "spin module set")
    names = {n for row in [*info.values(), *op.values()] for n in row["names"]}
    extra = pins.keys() - old.keys()
    check(len(extra) == 544 and not extra.intersection(info.keys() | op.keys()), "spin graph")
    graph, units = {}, {}
    for k in sorted(extra):
        check(re.fullmatch(r"XuGap\.\w+", k), k)
        src = spin / rel(k).with_suffix(".lean")
        check(not src.is_symlink() and tools["blob"](src) == pins[k], k)
        code, imports = checked_code(v, tools, src)
        check(all(i in pins or i.startswith("Mathlib.") for i in imports), k)
        graph[k] = extra.intersection(imports)
        found = ["XuGap." + n for n in v["DECL"].findall(code)]
        check(found and len(found) == len(set(found)) and names.isdisjoint(found), k)
        names.update(found)
        units[k] = (src, code, dict(source=sha(src), imports=imports, names=sorted(found)))
    check(len(names) == 6219, "union report count")
    list(graphlib.TopologicalSorter(graph).static_order())
    umbrella = (spin / "XuGap.lean").read_text()
    seen = set()
    todo = [line[7:] for line in umbrella.splitlines()]
    while todo:
        k = todo.pop()
        check(k in pins, k)
        if k in extra and k not in seen:
            seen.add(k)
            todo.extend(graph[k])
    check(seen == extra, "strict umbrella closure")
    inputs = {**info, **op, **{k: row[2] for k, row in units.items()}}
    save(out / "inputs.json", inputs)
    return root, tools, v, info, op, units, graph, spin, umbrella, inputs


def run(out, fields, jobs, dry=False):
    check(__debug__ and jobs > 0, "positive job count, assertions enabled")
    out.mkdir(parents=True)
    transfer = parent(out)
    root, tools, v, info, op, units, graph, spin, umbrella, inputs = plan(out, transfer)
    print("union sources", len(inputs), sha(out / "inputs.json"), flush=True)
    if dry:
        return
    lean, version, dirs = context(inputs, root)
    ops = out / "operator"
    transfer["run"](argparse.Namespace(directory=ops, fields=fields, jobs=jobs, sources_only=False))
    low = fields.resolve() if fields else ops / "fields"
    transfer["check_fields"](low, info, version)
    check(sha(ops / "audit.json") == OP_AUDIT and sha(ops / "inputs.json") == OP_INPUTS,
          "operator proof mismatch")
    lib = out / "lib"
    lib.mkdir()
    for k in [*info, *op, "AllOperatorTransfer"]:
        obj = rel(k)
        (lib / obj).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile((low if k in info else ops) / obj, lib / obj)

    def build(k):
        src, code, data = units[k]
        report, digest = compile_one(lean, [lib, *dirs], root, lib, k, src, spin)
        found = sorted(v["audit"](report, code, k))
        check(found == data["names"] and sha(src) == data["source"], k)
        return [sha(src), digest, found]

    audit = replay(graph, jobs, build)
    joint = lib / "AllUnified.lean"
    joint.write_text("import AllOperatorTransfer\n" + umbrella)
    report, _ = compile_one(lean, [lib, *dirs], root, lib, joint.stem, joint, lib)
    check(not report, "union import diagnostics")
    audit.update(json_read(ops / "audit.json"))
    audit.update(json_read(low / "audit.json"))
    check(audit.keys() == inputs.keys(), "union coverage")
    save(out / "audit.json", audit)
    objects = {k: sha(lib / rel(k)) for k in
               sorted(inputs.keys() | {"AllOperatorTransfer", "AllUnified"})}
    save(out / "objects.json", objects)
    stats = dict(modules=len(inputs), reports=sum(len(a[2]) for a in audit.values()),
                 version=version, inputs=sha(out / "inputs.json"), audit=sha(out / "audit.json"),
                 objects=sha(out / "objects.json"), transfer=TRANSFER, spin=SPIN)
    save(out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--fields", type=Path, help="trusted frozen parent replay")
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    run(args.directory.resolve(), args.fields, args.jobs, args.sources_only)
