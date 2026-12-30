"""Replay the root-gradient calculation on the original magnetic history.

The default builds all predecessors. To reuse the recorded author build,
supply --fields, --sector, --limit, --local, --fermion, --comparison, --localization, --separated, --loss and --turns together.
--sources-only needs no Lean binary. Requires Python 3.12+ and Git.
"""
from __future__ import annotations

import argparse
import graphlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REV = "2d385d748e198a5185106a8f8ba2905b2cb6c203"
MANIFEST = "55e666208e6b207396b887ef74627133df06d127ffe27e2dc5171cb0a1498571"
FAMILY = "XuGap.MagneticGrid.Centered."
END = FAMILY + "rootLimit.calendar"


def require(ok, msg):
    if not ok:
        raise ValueError(str(msg))


def sha(path):
    import hashlib
    require(path.is_file() and not path.is_symlink(), path)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources(out, api, rows):
    external = set(json.loads((out / "turns/sources.json").read_bytes()))
    external.update(json.loads((out / "turns/loss/sources.json").read_bytes()))
    require(set(rows) == {p.stem for p in HERE.glob("*.lean")}, "module list")
    require(len(rows) == 10 and not external.intersection(rows), "count or collision")
    graph, reports = {}, {}
    (out / "src").mkdir()
    for name, row in rows.items():
        require(re.fullmatch(r"Root[A-Za-z]+", name), name)
        src = HERE / (name + ".lean")
        require(row["source"] == str(src.relative_to(ROOT)) and sha(src) == row["sha256"], src)
        shutil.copyfile(src, out / "src" / src.name)
        text = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src.read_text(), flags=re.S))
        require(not api["FORBIDDEN"].search(text), name)
        imports = api["IMPORT"].findall(text)
        require(len(imports) == len(re.findall(r"(?m)^\s*import\b", text)), name)
        require(all(i in rows or i in external for i in imports), (name, imports))
        graph[name] = sorted(set(imports).intersection(rows))
        stated = reports[name] = api["PRINT"].findall(text)
        require(0 < len(stated) == row["reports"] == len(set(stated)), name)
        ns = FAMILY
        keys = re.findall(r"(?m)^(?:private )?(?:theorem|lemma) ([\w'.]+)", text)
        require(sorted(ns + key for key in keys) == sorted(stated), name)
    require(set(graph) - {i for s in graph.values() for i in s} == {"RootCalendar"}, "endpoints")
    claims = {d for ds in reports.values() for d in ds}
    require(len(claims) == sum(map(len, reports.values())) == 115, "claims")
    require(END in claims, END)
    for key in ("rootPoint.energy", "rootGreen.unique", "rootGreen.lower",
                "rootAdjoint.trace", "rootScore.variance", "RootPath.center", "rootTest.exact",
                "rootTest.remove", "rootTest.optimal", "rootCover.bound",
                "Schedule.rootFit.excess", "Schedule.rootFit.logarithmic", "rootFit.cutoff",
                "rootEnergy.fourier", "rootTrial.error", "rootTrial.link", "rootWeight.total",
                "rootTrial.bound", "rootTrial.optimal", "rootTrial.drop", "rootClock.total"):
        require(FAMILY + key in claims, key)
    order = list(graphlib.TopologicalSorter(graph).static_order())
    api["save"](out / "sources.json", {i: [rows[i]["sha256"], graph[i], reports[i]] for i in order})
    print("magnetic root noise", len(order), sha(out / "sources.json"), flush=True)
    return order, reports


def run(args):
    out = args.directory.resolve()
    out.mkdir(parents=True)
    pin = HERE / "PINNED_AUDIT.json"
    require(sha(pin) == MANIFEST, pin)
    spec = json.loads(pin.read_bytes())
    require(spec["input"] == REV, REV)
    parent, rows = spec["parent"], spec["modules"]
    driver = HERE.parent / "MagneticTurns/verify.py"
    for path in [driver, driver.with_name("PINNED_AUDIT.json"), *driver.parent.glob("*.lean")]:
        git = subprocess.check_output(["git", "show", REV + ":" + str(path.relative_to(ROOT))], cwd=ROOT)
        require(git == path.read_bytes(), path)
    require(sha(driver) == parent["driver"], driver)
    require(runpy.run_path(str(driver))["MANIFEST"] == parent["manifest"], driver)
    prev_driver = HERE.parent / "MagneticFermion/verify.py"
    cmp_driver = HERE.parent / "MagneticComparison/verify.py"
    loc_driver = HERE.parent / "MagneticLocalization/verify.py"
    sep_driver = HERE.parent / "MagneticSeparated/verify.py"
    loss_driver = HERE.parent / "MagneticLoss/verify.py"
    loss_pins = json.loads(driver.with_name("PINNED_AUDIT.json").read_bytes())["parent"]
    require(sha(loss_driver) == loss_pins["driver"], loss_driver)
    sep_pins = json.loads(loss_driver.with_name("PINNED_AUDIT.json").read_bytes())["parent"]
    require(sha(sep_driver) == sep_pins["driver"], sep_driver)
    loc_pins = json.loads(sep_driver.with_name("PINNED_AUDIT.json").read_bytes())["parent"]
    require(sha(loc_driver) == loc_pins["driver"], loc_driver)
    cmp_pins = json.loads(loc_driver.with_name("PINNED_AUDIT.json").read_bytes())["parent"]
    require(sha(cmp_driver) == cmp_pins["driver"], cmp_driver)
    pins = json.loads(cmp_driver.with_name("PINNED_AUDIT.json").read_bytes())["parent"]
    require(sha(prev_driver) == pins["driver"], prev_driver)
    prev = runpy.run_path(str(prev_driver))
    local_driver = HERE.parent / "MagneticLocal/verify.py"
    require(sha(local_driver) == json.loads(prev_driver.with_name("PINNED_AUDIT.json").read_bytes())
            ["parent"]["driver"], local_driver)
    api = runpy.run_path(str(local_driver))
    turns = (args.turns or out / "turns").resolve()
    loss = (args.loss or turns / "loss").resolve()
    separated = (args.separated or loss / "separated").resolve()
    localization = (args.localization or separated / "localization").resolve()
    comparison = (args.comparison or localization / "comparison").resolve()
    fermion = (args.fermion or comparison / "fermion").resolve()
    local = (args.local or fermion / "local").resolve()
    limit = (args.limit or local / "limit").resolve()
    sector = (args.sector or limit / "sector").resolve()
    native = sector / "fine/test/source/native"
    operators = native / "grid/operators"
    fields = (args.fields or operators / "fields").resolve()
    cmd = [sys.executable, "-I", "-B", "-W", "error", "-u", str(driver), str(out / "turns")]
    if args.sources_only or args.turns:
        cmd.append("--sources-only")
    if args.fields:
        cmd += ["--fields", str(fields)]
    subprocess.run(cmd, check=True, cwd=ROOT)
    require(sha(out / "turns/sources.json") == parent["inputs"], "predecessor inputs")
    order, requested = sources(out, api, rows)
    if args.sources_only:
        return
    if args.turns:
        require(api["image_stamp"](limit, sector, fields) == prev["EARLIER"], "earlier objects")
        require(prev["cache_digest"](local / "build") == prev["LOCAL_BUILD"], "local objects")
        require(prev["cache_digest"](fermion / "build") == pins["cache"], "fermion objects")
        require(prev["cache_digest"](comparison / "build") == cmp_pins["cache"], "comparison objects")
        require(prev["cache_digest"](localization / "build") == loc_pins["cache"], "localization objects")
        require(prev["cache_digest"](separated / "build") == sep_pins["cache"], "separated objects")
        require(prev["cache_digest"](loss / "build") == loss_pins["cache"], "loss objects")
        require(prev["cache_digest"](turns / "build") == parent["cache"], "turns objects")
    require(sha(turns / "sources.json") == parent["inputs"], "cached sources")
    require(sha(turns / "audit.json") == parent["audit"], "parent audit")
    require(sha(loss / "audit.json") == parent["loss_audit"] == loss_pins["audit"], "loss audit")
    require(sha(separated / "audit.json") == loss_pins["separated_audit"] == sep_pins["audit"], "separation audit")
    require(sha(localization / "audit.json") == sep_pins["localization_audit"] == loc_pins["audit"], "localization audit")
    require(sha(comparison / "audit.json") == loc_pins["comparison_audit"] == cmp_pins["audit"], "comparison audit")
    require(sha(fermion / "audit.json") == cmp_pins["fermion_audit"] == pins["audit"], "fermion audit")
    require(sha(local / "audit.json") == pins["local_audit"], "local audit")
    lean = shutil.which("lean")
    require(lean, "missing lean")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    require("commit 6caaee842e94" in version and "4.19.0" in version, version)
    deps = [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    require(sum((p / "Mathlib.olean").is_file() for p in deps) == 1, "one full Mathlib")
    build = out / "build"
    build.mkdir()
    (out / "logs").mkdir()
    libs = [build, turns / "build", loss / "build", separated / "build", localization / "build", comparison / "build", fermion / "build", local / "build", limit / "build", sector / "build",
            sector / "fine/build", sector / "fine/test/build", sector / "fine/test/source/build",
            native / "build", native / "grid/build", operators, fields]
    for p in deps:
        require(not any((p / k).exists() for k in ("XuGap", "XuGap.olean", "LocalBounds",
                    "AllMagneticLocal.olean", "AllMagneticFermion.olean",
                    "AllMagneticComparison.olean", "AllMagneticLocalization.olean", "AllMagneticSeparated.olean", "AllMagneticLoss.olean", "AllMagneticTurns.olean")), p)
    for p in libs + deps:
        require(not any((p / (k + ".olean")).exists() for k in [*rows, "AllMagneticRootNoise"]), p)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, libs + deps)))
    audit = {}

    def compile_one(name, declarations):
        src = out / "src" / (name + ".lean")
        obj = build / (name + ".olean")
        require(not obj.exists(), obj)
        command = [lean, "-j1", "-DwarningAsError=true", "--trust=0", "-R", str(out / "src"),
                   "-o", str(obj), str(src)]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, env=env, timeout=2400)
        log = out / "logs" / (name + ".txt")
        log.write_bytes(result.stdout + result.stderr)
        require(not result.returncode and not result.stderr and obj.is_file(), (name, log.read_text()[-1600:]))
        keys = api["reports"](name, result.stdout, declarations)
        if name in rows:
            require(sha(log) == rows[name]["log"] and sha(src) == rows[name]["sha256"], name)
        audit[name] = [sha(src), sha(log), keys]
        print(len(audit), name, len(keys), flush=True)

    for name in order:
        compile_one(name, requested[name])
    joint = out / "src/AllMagneticRootNoise.lean"
    keys = [END] + [FAMILY + k for k in ("rootGreen.unique", "RootPath.center", "rootTest.exact",
                                          "rootTest.remove", "rootCover.bound", "rootFit.cutoff",
                                          "rootTrial.link", "rootTrial.bound", "rootTrial.optimal")]
    joint.write_text("import AllMagneticTurns\nimport RootCalendar\n\n" +
                     "".join("#print axioms " + k + "\n" for k in keys))
    compile_one(joint.stem, keys)
    api["save"](out / "audit.json", audit)
    stats = dict(version=version, revision=REV, inputs=sha(out / "sources.json"), manifest=MANIFEST,
                 audit=sha(out / "audit.json"), turns_audit=parent["audit"], joint=sha(joint),
                 modules=len(order), reports=sum(len(row[2]) for row in audit.values()))
    api["save"](out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--sources-only", action="store_true")
    for label in ("fields", "sector", "limit", "local", "fermion", "comparison", "localization", "separated", "loss", "turns"):
        parser.add_argument("--" + label, type=Path)
    opts = parser.parse_args()
    if any((opts.sector, opts.limit, opts.local, opts.fermion, opts.comparison, opts.localization, opts.separated, opts.loss, opts.turns)) and not all(
            (opts.fields, opts.sector, opts.limit, opts.local, opts.fermion, opts.comparison, opts.localization, opts.separated, opts.loss, opts.turns)):
        parser.error("reuse requires --fields --sector --limit --local --fermion --comparison --localization --separated --loss --turns together")
    run(opts)
