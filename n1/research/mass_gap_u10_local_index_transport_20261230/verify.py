"""Check the pinned index criterion, both axiom inventories and an empty-kernel replay."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
pins = SimpleNamespace(**runpy.run_path(str(HERE / "pins.py")))
kernel = SimpleNamespace(**runpy.run_path(str(HERE / "kernel.py")))
check = pins.check
MANIFEST = {False: "069f85f179b236851c65cea087c95169aeb4ccb849c151d85ae45dcd5751540a",
            True: "cebc1016bff6ee96082b201a682ba957f8bbf8990e810704d1d8ee7d2bcab54c"}
REPLAY = "3bb25bbcc9d46ed63a5fd052a45bfb38070bdb81d5db8ca8e297de1192c2cbbf"
REPORTS = "abcdcc00ec23e80f7ad892558e167fb47703daa3190a9b8d4a0b3943b1978a0d"


def manifest(data):
    rows = {m: {"sha256": pins.digest(data.raw[m]), "imports": sorted(data.imports[m]),
                "reports": sorted(data.reports[m])} for m in sorted(data.raw)}
    return (json.dumps(rows, sort_keys=True, indent=1) + "\n").encode()


def joint(data):
    text = [
        "import XuGap.TransportAll",
        "open XuGap.LocalIndex",
        "example : XuGap.LocalIndex.FullClaim := XuGap.LocalIndex.full",
    ]
    return ("\n".join(text + ["#print axioms " + name for name in sorted(data.owners)])
            + "\n").encode()


def root(stage, name, suffix="lean"):
    return stage / (pins.module(name).replace(".", "/") + "." + suffix)


def populated(stage, data):
    check((stage / "manifest.json").read_bytes() == manifest(data), "manifest")
    for name, raw in data.raw.items():
        check(root(stage, name).read_bytes() == raw, name)
        check(root(stage, name, "olean").stat().st_size > 0, name)
    for ext in ("lean", "olean"):
        files = {p.relative_to(stage) for p in stage.rglob("*." + ext)
                 if p.name not in ("Replay.lean", "Joint.lean", "Joint.olean", "FieldsAudit.lean")}
        check(files == {root(stage, n, ext).relative_to(stage) for n in data.raw}, ext)


def arrange(stage, data, imported):
    stage.mkdir()
    (stage / "XuGap").mkdir()
    if pins.FIELDS in data.inputs:
        (stage / "LatticeGap").mkdir()
    (stage / "reports").mkdir()
    (stage / "manifest.json").write_bytes(manifest(data))
    reused = set()
    for name, raw in data.raw.items():
        root(stage, name).write_bytes(raw)
        if imported and name in data.inputs:
            check(root(imported, name).read_bytes() == raw, name)
            obj = root(imported, name, "olean")
            check(obj.stat().st_size, obj)
            shutil.copyfile(obj, root(stage, name, "olean"))
            reused.add(name)
    (stage / "reused.txt").write_text("".join(n + "\n" for n in sorted(reused)))
    return reused


def build(ward, data, stage, libs, reused, jobs):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join([str(stage), *libs]), LEAN_NUM_THREADS="1")
    needed = set(data.raw)
    done = set(reused)

    def job(name):
        options = []
        if name in data.local or name == "Joint":
            options.append("-DwarningAsError=true")
        elif name.startswith("ActualFilledCentered"):
            options.append("-Dlinter.unusedSectionVars=false")
        if name == "Joint":
            file, reports = stage / "Joint.lean", set(data.owners)
            file.write_bytes(joint(data))
        else:
            file, reports = root(stage, name), data.reports[name]
        out = ward.run(ward.PROJECT, "lean", "-j1", "--trust=0", *options, "-R", str(stage),
                       "-o", str(file.with_suffix(".olean")), str(file), env=env)
        if name == pins.SHIM and pins.FIELDS in data.inputs:
            check(not out.strip(), "unexpected output of shim")
            client = stage / "FieldsAudit.lean"
            client.write_text("import XuGap.CommonFieldsInput\n" +
                              "".join("#print axioms " + k + "\n" for k in sorted(reports)))
            out = ward.run(ward.PROJECT, "lean", "-j1", "--trust=0", "-R", str(stage),
                           str(client), env=env)
        (stage / "reports" / (name + ".log")).write_text(out + "\n")
        ward.check_reports(out, name, reports)

    running = {}
    print("Using", len(reused), "staged inputs", flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        while done != needed:
            ready = sorted(n for n in needed - done - set(running.values()) if data.imports[n] <= done)
            for name in ready[:jobs-len(running)]:
                running[pool.submit(job, name)] = name
            check(running, "cycle")
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(task)
                task.result()
                done.add(name)
                print(f"{len(done)}/{len(needed)} {name} {len(data.reports[name])} checked", flush=True)
    print("Joint client", len(data.owners), flush=True)
    job("Joint")
    compare(ward, data, stage)


def compare(ward, data, stage):
    check((stage / "Joint.lean").read_bytes() == joint(data), "joint source")

    def collect(m, expected):
        text = (stage / "reports" / (m + ".log")).read_text()
        ward.check_reports(text, m, expected)
        return {n: sorted(axes.split(", ")) if axes else []
                for n, axes in ward.REPORT.findall(re.sub(r"\n[ \t]+", " ", text.strip()))}

    new = {}
    for m in sorted(data.local):
        new.update(collect(m, data.reports[m]))
    public = collect("Joint", set(data.owners))
    check(new.keys() == data.owners.keys() and new == public, "report disagreement")
    report = pins.digest(json.dumps(new, sort_keys=True).encode())
    check(report == REPORTS, "unexpected axiom report hash")
    print(f"PASS {len(new)} identical individual and joint reports, {report}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--out", type=Path, help="use a new directory and keep the build")
    p.add_argument("--input-objects", type=Path, help="use matching one-probe inputs from a retained build")
    p.add_argument("--lattice", action="store_true", help="use the exact Fields module and graph shim")
    p.add_argument("--without-git", action="store_true", help="check source hashes only, omit Git history")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--sources-only", action="store_true")
    group.add_argument("--replay-only", type=Path, help="run the kernel on a retained build")
    a = p.parse_args()
    check(a.jobs > 0, "jobs")
    check(not ((a.sources_only or a.replay_only) and (a.out or a.input_objects)), "option conflict")
    ward = pins.locked(not a.without_git)
    data = pins.inventory(ward, not a.without_git)
    if a.lattice:
        pins.lattice_files(data, not a.without_git)
    identity = pins.digest(manifest(data))
    driver = pins.digest(kernel.program(pins))
    print("Manifest", identity, flush=True)
    print("Driver", driver, flush=True)
    check(identity == MANIFEST[a.lattice], "unexpected source inventory")
    check(driver == REPLAY, "unexpected replay driver")
    if a.sources_only:
        return
    libs = ward.packages(ward.PROJECT)
    if a.replay_only:
        stage = a.replay_only.resolve()
        populated(stage, data)
        compare(ward, data, stage)
        kernel.run(pins, ward, data, stage, libs)
        return
    with tempfile.TemporaryDirectory() as tmp:
        stage = a.out.resolve() if a.out else Path(tmp) / "build"
        reused = arrange(stage, data, a.input_objects)
        build(ward, data, stage, libs, reused, a.jobs)
        populated(stage, data)
        kernel.run(pins, ward, data, stage, libs)


if __name__ == "__main__":
    main()
