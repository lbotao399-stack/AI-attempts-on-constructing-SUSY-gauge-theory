"""Replay the centered fermion transfer, held comparison and sector application.

Use Python 3.12+, Lean 4.19 and the pinned Mathlib. The default builds
every predecessor. To reuse the recorded local, limit, sector and physical
field objects supply all four paths. --sources-only needs no Lean binary.
"""
from __future__ import annotations

import argparse
import graphlib
import hashlib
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
REV = "e2ca93fa6260d0a4f10d4a8a58a898a9644dbbbf"
MANIFEST = "ffbb27b07b3351317f86ecfd6e110d2153067316728533e26df63fe0de6c9a90"
LOCAL_BUILD = "83e468bc10e244c460ff5ff684d04ab09197ae11f38d50b4579547223d51d3c5"
EARLIER = "fac1eb31a0fe0f20c6eb8c525c6b8805c62fd8959af58c35e04a5f694cc30875"
DONOR = ROOT / "n1/research/mass_gap_u13_actual_native_real_bond_tags_dec29"
EXTRA = ["XuGap.originalNativeBondRawContinuous944", "XuGap.originalNativeBondDensityPositive944"]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(path):
    require(path.is_file() and not path.is_symlink(), path)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cache_digest(root):
    digest = hashlib.sha256()
    for f in sorted(root.rglob("*.olean")):
        digest.update(f.relative_to(root).as_posix().encode() + bytes([0]))
        digest.update(sha(f).encode() + bytes([10]))
    return digest.hexdigest()


def sources(out, api, rows):
    external = set()
    for pkg in ("MagneticGrid", "NativeGrid", "MagneticSource", "MagneticTest",
                "MagneticFine", "MagneticSector", "MagneticLimit"):
        external.update(json.loads((HERE.parent / pkg / "PINNED_AUDIT.json").read_bytes())["modules"])
    external.update(json.loads((out / "local/sources.json").read_bytes()))
    own = {name for name in rows if name.startswith("Fermion")}
    require(own == {p.stem for p in HERE.glob("*.lean")}, "local modules")
    require(len(own) == 11 and len(rows) == 16 and not external.intersection(rows), "counts or collision")
    graph, reports = {}, {}
    (out / "src/XuGap").mkdir(parents=True)
    for name, row in rows.items():
        require(re.fullmatch(r"(Fermion|XuGap\.Original)[A-Za-z0-9_]+", name), name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        src = ROOT / row["source"]
        require(src == (HERE if name in own else DONOR) / rel.name, src)
        require(sha(src) == row["sha256"], src)
        if name not in own:
            raw = subprocess.check_output(["git", "show", REV + ":" + row["source"]], cwd=ROOT)
            require(raw == src.read_bytes(), src)
            require(sha(DONOR / ("ROOT_" + src.stem + ".txt")) == row["log"], src)
        shutil.copyfile(src, out / "src" / rel)
        text = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src.read_text(), flags=re.S))
        require(not api["FORBIDDEN"].search(text), name)
        imports = api["IMPORT"].findall(text)
        require(len(imports) == len(re.findall(r"(?m)^\s*import\b", text)), name)
        require(all(i in rows or i in external or i == "Mathlib" or i.startswith("Mathlib.")
                    for i in imports), (name, imports))
        graph[name] = sorted(set(imports).intersection(rows))
        stated = reports[name] = api["PRINT"].findall(text)
        require(0 < len(stated) == row["reports"] == len(set(stated)), name)
        ns = "XuGap.EnergyUnits." if name == "FermionSector" else "XuGap.MagneticGrid.Centered."
        keys = re.findall(r"(?m)^(?:private )?(?:theorem|lemma) ([\w'.]+)", text)
        expected = [ns + key if name in own else key for key in keys]
        additional = [k.split(".")[-1] for k in EXTRA] if name.endswith("BondNoise944") else []
        require(sorted(expected) == sorted(stated + additional), name)
    require(set(graph) - {i for s in graph.values() for i in s} == {"FermionSector"}, "endpoints")
    require(sum(len(reports[i]) for i in own) == 287, "own declarations")
    require(sum(map(len, reports.values())) == 304, "declarations")
    for key in ("Schedule.degree_cost", "Schedule.through_mesh", "Draw.read", "joint_limit",
                "chart_ratio", "onePoint.bound", "onePoint.original", "gap_of_held_fields"):
        require(any(s.endswith("." + key) for names in reports.values() for s in names), key)
    order = list(graphlib.TopologicalSorter(graph).static_order())
    api["save"](out / "sources.json", {i: [rows[i]["sha256"], graph[i], reports[i]] for i in order})
    print("centered transfer", len(order), sha(out / "sources.json"), flush=True)
    return order, reports


def run(args):
    out = args.directory.resolve()
    out.mkdir(parents=True)
    pin = HERE / "PINNED_AUDIT.json"
    require(sha(pin) == MANIFEST, pin)
    spec = json.loads(pin.read_bytes())
    require(spec["input"] == REV, REV)
    parent, rows = spec["parent"], spec["modules"]
    driver = HERE.parent / "MagneticLocal/verify.py"
    require(sha(driver) == parent["driver"], driver)
    api = runpy.run_path(str(driver))
    require(api["MANIFEST"] == parent["manifest"], driver)
    local = (args.local or out / "local").resolve()
    limit = (args.limit or local / "limit").resolve()
    sector = (args.sector or limit / "sector").resolve()
    native = sector / "fine/test/source/native"
    operators = native / "grid/operators"
    fields = (args.fields or operators / "fields").resolve()
    cmd = [sys.executable, "-I", "-B", "-W", "error", "-u", str(driver), str(out / "local")]
    if args.sources_only or args.local:
        cmd.append("--sources-only")
    if args.fields:
        cmd += ["--fields", str(fields)]
    subprocess.run(cmd, check=True, cwd=ROOT)
    require(sha(out / "local/sources.json") == parent["inputs"], "parent inputs")
    order, requested = sources(out, api, rows)
    if args.sources_only:
        return
    if args.local:
        require(api["image_stamp"](limit, sector, fields) == EARLIER, "earlier objects")
        require(cache_digest(local / "build") == LOCAL_BUILD, "local objects")
    require(sha(local / "sources.json") == parent["inputs"], "cached sources")
    require(sha(local / "audit.json") == parent["audit"], "parent audit")
    require(sha(limit / "audit.json") == parent["limit_audit"], "limit audit")
    lean = shutil.which("lean")
    require(lean, "missing lean")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    require("commit 6caaee842e94" in version and "4.19.0" in version, version)
    deps = [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    require(sum((p / "Mathlib.olean").is_file() for p in deps) == 1, "one full Mathlib")
    build = out / "build"
    (out / "logs").mkdir()
    shutil.copytree(local / "build/XuGap", build / "XuGap")
    shutil.copyfile(local / "build/XuGap.olean", build / "XuGap.olean")
    libs = [build, local / "build", limit / "build", sector / "build", sector / "fine/build",
            sector / "fine/test/build", sector / "fine/test/source/build", native / "build",
            native / "grid/build", operators, fields]
    for p in deps:
        require(not any((p / k).exists() for k in ("XuGap", "XuGap.olean", "LocalBounds",
                    "AllMagneticLocal.olean", "AllMagneticFermion.olean")), p)
    for p in libs + deps:
        require(not any((p / Path(*k.split(".")).with_suffix(".olean")).exists() for k in rows), p)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, libs + deps)))
    audit = {}

    def compile_one(name, declarations):
        rel = Path(*name.split("."))
        src = out / "src" / rel.with_suffix(".lean")
        obj = build / rel.with_suffix(".olean")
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
    joint = out / "src/AllMagneticFermion.lean"
    joint.write_text("import AllMagneticLocal\nimport FermionSector\n\n" +
                     "".join("#print axioms " + k + "\n" for k in EXTRA))
    compile_one(joint.stem, EXTRA)
    api["save"](out / "audit.json", audit)
    stats = dict(version=version, revision=REV, inputs=sha(out / "sources.json"), manifest=MANIFEST,
                 audit=sha(out / "audit.json"), local_audit=parent["audit"], joint=sha(joint),
                 modules=len(order), reports=sum(len(row[2]) for row in audit.values()))
    api["save"](out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--sources-only", action="store_true")
    for label in ("fields", "sector", "limit", "local"):
        parser.add_argument("--" + label, type=Path)
    opts = parser.parse_args()
    if any((opts.sector, opts.limit, opts.local)) and not all((opts.fields, opts.sector, opts.limit, opts.local)):
        parser.error("reuse requires --fields --sector --limit --local together")
    run(opts)
