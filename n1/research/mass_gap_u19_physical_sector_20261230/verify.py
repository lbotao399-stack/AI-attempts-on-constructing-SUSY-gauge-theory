"""Check every source and replay the conditional reduction from the empty kernel."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import runpy
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
TOOLS = runpy.run_path(str(HERE / "sources.py"))
V, C, ENTRY = [TOOLS[k] for k in ("V", "C", "ENTRY")]
path, reports = V["path"], V["reports"]
check, digest, dump, pinned = [C[k] for k in ("check", "digest", "dump", "pinned")]
HISTORICAL = ["GoT.gapOfTheory", "XuGap.MultipletChart.gap_from_continuum"]


def compiler(packages):
    project = HERE.parent / "mass_gap_formal_20261227"
    lean = Path(sp.check_output(["elan", "which", "lean"], text=True).strip()).resolve()
    version = sp.check_output([lean, "--version"], text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94," in version, version)
    raw = pinned((project / "lake-manifest.json").read_bytes(),
                 "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
                 "Lake lockfile")
    root = (packages or project / ".lake/packages").resolve()
    libs = []
    for pkg in json.loads(raw)["packages"]:
        d = root / pkg["name"]
        rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=d, text=True).strip()
        check(rev == pkg["rev"], "wrong package revision " + pkg["name"])
        lib = (d / ".lake/build/lib/lean").resolve()
        if pkg["name"] != "Cli" or lib.is_dir():
            check(lib.is_dir(), "build package " + str(d))
            libs.append(lib)
    check(any((x / "Mathlib.olean").is_file() for x in libs), "missing Mathlib")
    print(version, "packages", len(json.loads(raw)["packages"]), flush=True)
    return lean, libs


def driver(raw, queries):
    """Retain the pinned GoT replay conditions and add these entry points and linkage tests."""
    code = raw.decode()
    names = sorted(sum(queries.values(), []))
    check(all(re.fullmatch(r"PhysicalSector\.[A-Za-z0-9_'.]+", n) for n in names), "bad name")
    extra = ",\n    ".join(chr(96) + n for n in names)
    checks = r'''  let some result := s.info[`PhysicalSector.reduction]? | refuse "no reduction"
  unless (result matches .thmInfo _) && result.levelParams.isEmpty &&
      result.type == mkConst `PhysicalSector.Claim do refuse "reduction type"
  let some a := s.info[`PhysicalSector.h1]? | refuse "missing H1 comparison"
  let some b := s.info[`XuGap.MultipletChart.gap_from_continuum]? | refuse "missing H1"
  unless (a matches .thmInfo _) && (b matches .thmInfo _) &&
      a.levelParams == b.levelParams && a.type == b.type do refuse "H1 type mismatch"
  unless s.origin[b.name]? == some `XuGap.ContinuumGap do refuse "H1 origin"
  let extra : List Name := [
    ROOTS]
  for n in extra do
    let some m := s.origin[n]? | refuse s!"missing {n}"
    unless m.getRoot == `PhysicalSector do refuse s!"wrong origin {m}"
  for m in verified.toList do
    unless s.modules.contains m do refuse s!"unreachable module {m}"
  let analytic ← closure s.info [result.name]
  for n in [`PhysicalSector.measured_gap, `PhysicalSector.measurements,
            `PhysicalSector.magnetic_positive, `PhysicalSector.massless_lattice,
            `PhysicalSector.faithful, `PhysicalSector.signed, `PhysicalSector.running,
            `PhysicalSector.odd_local, `PhysicalSector.extreme, `GoT.Physical.weyl,
            `XuGap.Filled.cell_numerator, `Recon.orderedKernel, `WardReal.wardAtRealTime] do
    unless analytic.contains n do refuse s!"reduction bypasses {n}"
  let comparison ← closure s.info [a.name]
  for n in [`PhysicalSector.measured_gap, `PhysicalSector.measurements] do
    unless comparison.contains n do refuse s!"comparison bypasses {n}"
  let all ← closure s.info (theoremName :: b.name :: literals ++ extra)'''.replace("ROOTS", extra)
    edits = [
        ("def entry := " + chr(96) + "GapOfTheory", "def entry := " + chr(96) + ENTRY),
        ("  let all ← closure s.info (theoremName :: literals)", checks),
        ("  return 0\n",
         '  IO.println s!"PASS PhysicalSector.reduction : PhysicalSector.Claim, H1 type, '
         'shared measurement proof, {extra.length} local roots"\n  return 0\n'),
    ]
    for old, new in edits:
        check(code.count(old) == 1, "unexpected replay file " + old)
        code = code.replace(old, new)
    return code.encode()


def environment(dirs):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, dirs)), LEAN_NUM_THREADS="1",
               LEAN_ABORT_ON_PANIC="1")
    return env


def kernel(stage, lean, libs, texts, program, queries):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        apart = work / "statement"
        for name in ("GoT.Defs", "GoT.Stmt.Root"):
            src = path(name)
            obj = src.with_suffix(".olean")
            (apart / src).parent.mkdir(parents=True, exist_ok=True)
            (apart / src).write_bytes(texts[name])
            sp.run([lean, "-j1", "--trust=0", "-o", obj, src], cwd=apart,
                   env=environment([apart, *libs]), timeout=3600, check=True)
            check((apart / obj).read_bytes() == (stage / obj).read_bytes(), "statement " + name)
        print("PASS separate GoT statement objects", flush=True)
        (work / "modules.txt").write_text("".join(n + "\n" for n in sorted(texts)))
        (work / "Replay.lean").write_bytes(program)
        cmd = [lean, "-s65536", "--run", "Replay.lean", stage, apart, "modules.txt",
               lean.parents[1] / "lib/lean", *libs]
        out = []
        with sp.Popen(cmd, cwd=work, env=environment([]), stdout=sp.PIPE,
                      stderr=sp.STDOUT, text=True) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                out.append(line)
            code = proc.wait()
        result = "".join(out)
        check(code == 0 and "the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root" in result
              and "PASS PhysicalSector.reduction : PhysicalSector.Claim, H1 type, "
              f"shared measurement proof, {sum(map(len, queries.values()))} local roots" in result,
              "empty kernel replay")


def compile_module(stage, lean, libs, name, queries=None):
    src, obj = path(name), path(name, ".olean")
    flags = ["-j1", "--trust=0"]
    if queries:
        flags += ["-s65536", "-DElab.async=false", "-DwarningAsError=true"]
    proc = sp.run([lean, *flags, "-o", obj, src], cwd=stage, env=environment([stage, *libs]),
                  timeout=21600, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    out = proc.stdout
    (stage / "reports" / (name + ".log")).write_text(out)
    check(proc.returncode == 0 and (stage / obj).is_file() and
          not any(s in out for s in ("declaration uses 'sorry'", "sorryAx", "PANIC", "error:")),
          f"{name} exit {proc.returncode}\n{out[-2600:]}")
    return reports(name, out, queries) if queries else {}


def build(stage, lean, libs, meta, inherited, jobs):
    graph = meta["graph"]
    check(all(set(graph[n]) <= inherited for n in inherited), "incomplete import closure")
    order = TopologicalSorter({n: set(req) - inherited for n, req in graph.items()
                               if n not in inherited})
    order.prepare()
    readings, todo = {}, {}
    count = len(inherited)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                q = meta["queries"].get(name)
                todo[pool.submit(compile_module, stage, lean, libs, name, q)] = name
            for job in wait(todo, return_when=FIRST_COMPLETED).done:
                name = todo.pop(job)
                try:
                    result = job.result()
                except BaseException:
                    for other in todo:
                        other.cancel()
                    raise
                check(not readings.keys() & result.keys(), "duplicate report")
                readings.update(result)
                order.done(name)
                count += 1
                print(count, name, len(result), flush=True)
    check(count == len(graph) and set(readings) == set(sum(meta["queries"].values(), [])),
          "missing build results")
    print(f"PASS {count - len(inherited)} compiled here, {len(readings)} reports", flush=True)
    (stage / "readings.json").write_bytes(dump(readings))
    roots = [*HISTORICAL, *sorted(readings)]
    (stage / "Joint.lean").write_text(
        f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in roots))
    joint = compile_module(stage, lean, libs, "Joint", roots)
    check(readings == {k: v for k, v in joint.items() if k not in HISTORICAL},
          "joint historical report mismatch")
    (stage / "joint.json").write_bytes(dump(joint))
    print(f"PASS joint reports {len(joint)} including GoT and H1, {digest(dump(joint))}",
          flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--out", type=Path, help="new directory for build and reports")
    p.add_argument("--packages", type=Path, help="Lake package directory for the pinned lockfile")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="check sources and driver only")
    mode.add_argument("--replay-only", type=Path, help="check sources and replay supplied objects")
    mode.add_argument("--input-objects", type=Path, help="reuse just the upstream objects")
    a = p.parse_args()
    check(a.jobs > 0 and not ((a.sources_only or a.replay_only) and a.out), "invalid options")
    texts, meta, raw = TOOLS["dependencies"]()
    base = set(texts)
    queries = TOOLS["client"](texts, meta)
    program = driver(raw, queries)
    print("Replay driver", digest(program), flush=True)
    if a.sources_only:
        return
    lean, libs = compiler(a.packages)
    if a.replay_only:
        root = a.replay_only.resolve()
        for n in texts:
            check((root / path(n)).read_bytes() == texts[n], "source mismatch " + n)
            obj = root / path(n, ".olean")
            check(obj.is_file() and obj.stat().st_size, "object missing " + n)
        kernel(root, lean, libs, texts, program, queries)
        return
    with tempfile.TemporaryDirectory() as tmp:
        root = a.out.resolve() if a.out else Path(tmp) / "build"
        V["stage_sources"](root, texts, libs)
        (root / "manifest.json").write_bytes(dump(meta))
        if a.input_objects:
            V["import_objects"](root, texts, a.input_objects.resolve(), base)
        build(root, lean, libs, meta, base if a.input_objects else set(), a.jobs)
        kernel(root, lean, libs, texts, program, queries)


if __name__ == "__main__":
    main()
