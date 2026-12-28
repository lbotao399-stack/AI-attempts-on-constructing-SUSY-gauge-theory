"""Supplemental Lean 4.32 replay. Original Lean files and toolchains remain in place."""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GAP = Path("n1/research/mass_gap_formal_20261227")
WARD = ROOT / "n1/research/overlap_adjoint_20261205/joint_ward_20261227/ce"
LIE = ROOT / "research/october_ym_reproduction_20261125/one_loop/replay.py"
COMPILER = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
MANIFEST = "015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd"
SNAPSHOTS = {
    (344, "dd7b0e1d04cd7be1b9f87d2dbbbe0282d565d4ae613bada6c73f7587017f6b09"): "0dbd0f4f",
    (361, "245064d5bb00a6992434c9a030bd2876478cc84333d71f26911c86aa40eed1b5"): "bf98aac1",
    (379, "fc807b8bc2399bc0a86496153ed9e338381c890a75f2679fc8af8ee58ad11447"): "17dbdaf1",
    (402, "ecd2d70cda578704747cb3b032d4eb9a1d8be1faec1c75a72689f50d403049da"): "8050f274",
    (419, "7997c55dbfaf70917b8acbc46382a2a1759e87db5d5260e26a8962909e35769b"): "0859053e",
}
STAGED = {
    "standalone": (75, "1334a337ce43866af0d655ef076940814b6307ea2411a523b592867604997bd6"),
    "october": (28, "23e98126bb2138b3e9c22b665b5132a1b7970fecefbe75297674c7974111a6c1"),
    "november": (4, "1a3de3dba14ef62110eb803e415277d369e9b825728d34f8a241d33676d699d9"),
    "0dbd0f4f": (241, "0f3fba2fd1a63411f35a692cb1e44e367fd21397915bdc036b3842ffb3324638"),
    "bf98aac1": (258, "cea39d491661578487679e8b370c0c592bc15bcaf2385b88de28269ca5021533"),
    "17dbdaf1": (276, "c27bc34e2a61f849a6131d35f8331fbd976e453ae3e7c75a7a80bd5c9c8214d6"),
    "8050f274": (299, "c617c1af43f0009d109b76f108719806d3815479bbeeb61e8955293f61cb6cd9"),
    "0859053e": (316, "3c35b5d1bfe0c5fcf16db899ab7faf6173bc8d2597ca0f8689bb8a4e2be684c6"),
}
XU_REPORTS = {241: 2307, 258: 2367, 276: 2450, 299: 2545, 316: 2603}
DONORS = {
    "october": (563, "d1a1e90679446806f9b73feb5b72da52388040101a376ae75e5aa2a819431e2e"),
    "november": (444, "011870939e22718d61d25a82b017a34ef552f4eac6faf8bfb7e10ad2ecbb62e8"),
}
OCTOBER = set("""
ActualStiffnessScalar Extensions NativeWardMargin NegativeWardSupplier
OctoberAxialFaceSlide OctoberBindings OctoberCenteredTabs OctoberContourBounds
OctoberCurvatureWidth OctoberFilmRegular OctoberFineStrip OctoberHessianGrid
OctoberHessianLimit OctoberHessianResponse OctoberHessianWard OctoberInterface
OctoberInversePrice OctoberMarkedRegulator OctoberPhysicalShell OctoberRadialWeights
OctoberSU2Slope OctoberShell OctoberTorusWeight PhysicalWard ScalarRootReplay
Shooting Stability TargetedKernel
""".split())
NOVEMBER = {"Miranda", "Runs", "OctoberInterface", "Extensions"}
SCOPES = ("standalone", "xu", "october", "november", "ward")
IMPORT = re.compile(r"^(?:(?:public|meta|private) +)*import +([\w.]+)", re.M)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def pin(entries):
    text = "".join(f"{h}  {key}\n" for key, h in sorted(entries.items(), key=lambda item: str(item[0])))
    return len(entries), digest(text.encode())


def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def inventory():
    files = {}
    for top in ("lean", "research", "n1"):
        for base, dirs, names in os.walk(ROOT / top):
            dirs[:] = [s for s in dirs if not s.startswith(".")]
            for name in names:
                if name.endswith(".lean"):
                    f = Path(base) / name
                    files[f.relative_to(ROOT)] = sha(f)
    stamp = pin(files)
    require(stamp in SNAPSHOTS, f"unexpected repository source set {stamp}")
    modules = {}
    for f in files:
        key = f.relative_to(GAP).with_suffix("").as_posix().replace("/", ".") if f.is_relative_to(GAP) else f.stem
        require(key not in modules, f"duplicate module {key}")
        modules[key] = f
    require((OCTOBER | NOVEMBER) <= modules.keys(), "missing donor interface")
    return files, modules, stamp


def compiler(args):
    co = args.lean.resolve()
    banner = subprocess.check_output([co, "--version"], text=True).strip()
    require("version 4.32.0," in banner and COMPILER in banner, banner)
    math = args.mathlib.resolve()
    require(sha(math / "lake-manifest.json") == MANIFEST, "Mathlib manifest")
    require((math / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.32.0", "Mathlib toolchain")
    if (math / ".git").exists():
        head = subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"], text=True).strip()
        require(head == "81a5d257c8e410db227a6665ed08f64fea08e997", "Mathlib revision")
    roots = [math / ".lake/build/lib/lean", *sorted(math.glob(".lake/packages/*/.lake/build/lib/lean"))]
    require((roots[0] / "Mathlib").is_dir(), "build Mathlib first")
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads),
               PATH=str(co.parent) + os.pathsep + os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str, roots)), CUDA_VISIBLE_DEVICES="",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    env.pop("LEAN_SRC_PATH", None)
    return co, banner, env


def adaptations():
    """One exact replacement per line, indexed in the original source."""
    edits = {}
    for row in (HERE / "edits.jsonl").read_text().splitlines():
        k, line, before, after = json.loads(row)
        edits.setdefault(k, []).append((line - 1, before, after))
    return edits


def apply_edits(k, raw, edits):
    lines = raw.splitlines(keepends=True)
    pos, chunks = 0, []
    for at, old, new in edits.get(k, []):
        end = at + len(old.splitlines(keepends=True))
        require(pos <= at <= len(lines) and "".join(lines[at:end]) == old, (k, at + 1))
        chunks.extend(("".join(lines[pos:at]), new))
        pos = end
    chunks.extend(lines[pos:])
    return "".join(chunks)


def select(scope, modules):
    gap = {k for k, path in modules.items() if path.is_relative_to(GAP)}
    if scope == "xu":
        return gap | {"MassGapBootstrap", "ChiralRootDescent"}
    if scope == "standalone":
        return modules.keys() - gap - OCTOBER - NOVEMBER
    return OCTOBER if scope == "october" else NOVEMBER


def stage(scope, args, out, modules, raw_pins):
    sources, imports, donors = {}, {}, {}
    edits = adaptations()
    repo = select(scope, modules)
    src = out / "src"
    src.mkdir()

    def put(key, data):
        require(key not in sources and re.fullmatch(r"\w+(?:\.\w+)*", key), key)
        f = src / (key.replace(".", "/") + ".lean")
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(data)
        sources[key] = f
        imports[key] = set(IMPORT.findall(data.decode()))

    for k in sorted(repo):
        f = modules[k]
        raw = (ROOT / f).read_bytes()
        require(digest(raw) == raw_pins[f], f)
        text = apply_edits(k, raw.decode(), edits)
        queries = re.compile(r"^[ \t]*#(?:guard_msgs|print axioms).*", re.M)
        require(queries.findall(text) == queries.findall(raw.decode()), f"changed audit directives in {k}")
        put(k, text.encode())

    group = SNAPSHOTS[pin(raw_pins)] if scope == "xu" else scope
    require(pin({k: sha(f) for k, f in sources.items()}) == STAGED[group], "staged source mismatch")
    if scope in DONORS:
        root = args.ym if scope == "october" else args.qcd / "proof"
        if scope == "october":
            require(sha(LIE) == "cc87aa91009a83b0c463b4831391e242d12a49e0b5cd46031f856fe4f65c641a", LIE)
            dst = out / "OctoberSU2Lie.lean"
            runpy.run_path(str(LIE))["write_lie_source"](root, dst)
            require(sha(dst) == "8349ed84afd200401b13aa9f7001b8b575c7830d99414adadb435c7464ff7605", dst)
            put("OctoberSU2Lie", dst.read_bytes())
        pending = set().union(*imports.values())
        while pending:
            k = pending.pop()
            if k in sources or not k.startswith("YM."):
                continue
            require(re.fullmatch(r"YM(?:\.\w+)+", k), k)
            data = (root / (k.replace(".", "/") + ".lean")).read_bytes()
            donors[k] = digest(data)
            put(k, data)
            pending.update(imports[k])
        require(pin(donors) == DONORS[scope], f"{scope} dependency mismatch {pin(donors)}")

    for k, deps in imports.items():
        for dep in deps - sources.keys():
            require(dep.split(".")[0] in {"Lean", "Std", "Init", "Mathlib", "Batteries", "Qq", "Aesop"}, (k, dep))
    return sources, imports, repo, donors


def kernel_audit(out, sources, co, env, threads):
    mods = sorted(sources)
    program = (HERE / "Audit.in").read_text()
    program = program.replace("-- IMPORTS", "\n".join("import " + k for k in mods))
    program = program.replace("-- MODULES", ",\n    ".join(map(json.dumps, mods)))
    (out / "Audit.lean").write_text(program)
    path = out / "audit.jsonl"
    with path.open("xb") as f:
        rc = subprocess.run([co, f"-j{threads}", "--trust=0", "Audit.lean"], cwd=out, env=env,
                            stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL).returncode
    require(rc == 0, f"kernel audit failed, see {path}")
    totals, seen, declarations = {}, {}, {}
    for row in path.read_text().splitlines():
        k, (a, b) = json.loads(row)
        require(k in sources, k)
        if isinstance(a, int):
            require(k not in totals and b == seen.get(k, 0) <= a, k)
            totals[k] = a, b
        else:
            require(set(b) <= {"propext", "Classical.choice", "Quot.sound"}, a)
            seen[k] = seen.get(k, 0) + 1
            declarations.setdefault(k, set()).add(a)
    require(set(totals) == set(mods), "incomplete environment scan")
    return totals, declarations


def public_reports(sources, declarations):
    """Resolve the parent verifier's exported names in each compiled module."""
    found = set()
    for k, src in sources.items():
        code = src.read_text()
        guarded = re.compile(r"(?m)^#guard_msgs in\n#print axioms ([\w'.]+)$")
        require(len(guarded.findall(code)) == (72 if k == "LocalBounds.Small" else 0), k)
        for name in re.findall(r"(?m)^#print axioms ([\w'.]+)$", guarded.sub("", code)):
            if "." not in name:
                name = k + "." + name
            require(name in declarations.get(k, ()) and name not in found, (k, name))
            found.add(name)
    require(len(found) == XU_REPORTS[len(sources)], "public statement coverage")
    return len(found)


def compile_group(scope, args, out, co, env, modules, raw_pins):
    sources, imports, repo, donors = stage(scope, args, out, modules, raw_pins)
    objects, logs = out / "objects", out / "logs"
    objects.mkdir()
    logs.mkdir()
    env = dict(env, LEAN_PATH=str(objects) + os.pathsep + env["LEAN_PATH"])
    roots = {k.split(".")[0] for k in sources}
    for d in env["LEAN_PATH"].split(os.pathsep)[1:]:
        for key in roots:
            require(not (Path(d) / key).exists() and not (Path(d) / (key + ".olean")).exists(),
                    f"shadowing build root {key} in {d}")
    deps = {k: imports[k] & sources.keys() for k in sources}
    pins = {k: sha(path) for k, path in sources.items()}
    write(out / "inputs.json", {k: [pins[k], sorted(deps[k])] for k in sources})
    print(scope, len(sources), "modules", pin(pins)[1], flush=True)

    def build(k):
        obj = objects / (k.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (k + ".log")
        flags = []
        if k in donors:
            flags = (["-DmaxHeartbeats=0", "-DmaxRecDepth=4096"] if scope == "october"
                     else ["-DautoImplicit=false"])
        if k == "XuGap" or k.startswith(("XuGap.", "LocalBounds.")):
            flags = ["-Dbackward.isDefEq.respectTransparency=false"]
        cmd = [co, f"-j{args.threads}", "--trust=0", *flags, "-R", ".", "-o", obj,
               sources[k].relative_to(out / "src")]
        start = time.monotonic()
        with log.open("xb") as stream:
            result = subprocess.run(cmd, cwd=out / "src", env=env, stdin=subprocess.DEVNULL,
                                    stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text()
        require(result.returncode == 0 and obj.is_file(), f"{k} failed, see {log}")
        require(sha(sources[k]) == pins[k] and "sorryAx" not in text and
                not re.search(r"declaration uses .sorry.", text), log)
        return dict(module=k, seconds=round(time.monotonic() - start, 3), source=pins[k],
                    log=sha(log), olean=sha(obj), warnings=text.count("warning:"),
                    reports=len(re.findall(r"depends on axioms:|does not depend on any axioms", text)))

    children = {k: set() for k in sources}
    for k in deps:
        for d in deps[k]:
            children[d].add(k)
    rank = {}
    # Schedule longest downstream chains first. No child can start before all imports pass.
    def height(k):
        if k not in rank:
            rank[k] = 1 + max((height(child) for child in children[k]), default=0)
        return rank[k]

    done, live, pending = {}, {}, set(sources)
    with (out / "records.jsonl").open("x") as receipt, ThreadPoolExecutor(args.jobs) as pool:
        while pending or live:
            ready = sorted((k for k in pending if deps[k] <= done.keys()), key=lambda k: (-height(k), k))
            for k in ready[:args.jobs - len(live)]:
                pending.remove(k)
                live[pool.submit(build, k)] = k
            require(live, f"unresolved imports {sorted(pending)}")
            for future in wait(live, return_when=FIRST_COMPLETED).done:
                k = live.pop(future)
                row = done[k] = future.result()
                print(json.dumps(row, sort_keys=True), file=receipt, flush=True)
                print(len(done), k, row["seconds"], flush=True)
    require(done.keys() == sources.keys(), "incomplete build")
    audit, declarations = kernel_audit(out, sources, co, env, args.threads)
    exported = public_reports(sources, declarations) if scope == "xu" else None
    if scope == "xu":
        require(exported == sum(r["reports"] for r in done.values()), "public report count")
    for k, row in done.items():
        require(row["source"] == sha(sources[k]) and row["log"] == sha(logs / (k + ".log")), k)
        require(row["olean"] == sha(objects / (k.replace(".", "/") + ".olean")), k)
    return dict(modules=len(audit), project=len(repo), donor=len(donors), public_xu=exported,
                generated=int(scope == "october"), imported_sources=pin(pins)[1],
                constants=sum(a for a, _ in audit.values()), theorems=sum(b for _, b in audit.values()),
                repo_constants=sum(audit[k][0] for k in repo), repo_theorems=sum(audit[k][1] for k in repo),
                warnings=sum(r["warnings"] for r in done.values()),
                reports=sum(r["reports"] for r in done.values()),
                audit=sha(out / "audit.jsonl"), inputs=sha(out / "inputs.json"),
                records=sha(out / "records.jsonl"))


def ward(args, out, env):
    driver = shutil.which("lean", path=env["PATH"])
    require(driver and Path(driver).resolve() == args.lean.resolve(), "Ward Lean binary")
    files = [*WARD.glob("*.py"), *WARD.glob("*.lean")]
    require(pin({f.name: sha(f) for f in files}) ==
            (24, "28b67eac7d86088b1ab36cb6a031cefcba6224ea5207b694f07c5c2b43eb544a"),
            "Ward script or template mismatch")
    # The existing generator checks its matrix and proof manifests before handing off to Lean.
    run = out / "generated"
    with (out / "generation.log").open("xb") as f:
        subprocess.run([sys.executable, "-I", "-B", "-W", "error", WARD / "run.py",
                        run, "--mode", "sources"], env=env, check=True, stdout=f, stderr=subprocess.STDOUT)
    guard = run / "check_core.py"
    original = guard.read_text()
    require(original.count("4.19.0") == 3 and original.count("6caaee842e94") == 2, guard)
    guard.write_text(original.replace("4.19.0", "4.32.0").replace("6caaee842e94", COMPILER[:12]))
    with (out / "verification.log").open("xb") as f:
        subprocess.run([sys.executable, "-I", "-B", "-W", "error", "verify_lean.py",
                        str(args.jobs), "fields"], env=env, cwd=run, check=True, stdout=f,
                       stderr=subprocess.STDOUT)
    proofs = run / "proofs"
    result = json.loads((proofs / "verified.json").read_bytes())
    require(result["inputs"] == sha(proofs / "inputs.json") ==
            "a7a552bd97cd3dea41f7037a0985257fbb100ac9aaad400e9d082f6ae5524762", "Ward input graph")
    require(result["records"] == sha(proofs / "records.jsonl"), "Ward record hash")
    inputs = json.loads((proofs / "inputs.json").read_bytes())
    records = list(map(json.loads, (proofs / "records.jsonl").read_text().splitlines()))
    require(len(inputs) == len(records) == len(dict(records)) == result["modules"] == 6091 and
            set(inputs) == set(dict(records)), "incomplete Ward build")
    require(sum(r["reports"] for _, r in records) == result["reports"] == 21158, "Ward reports")
    for k, r in records:
        require(sha(proofs / (k + ".olean")) == r["olean"], k)
        require(sha(proofs / (k + ".lean")) == inputs[k]["sha256"] == r["lean"], k)
        require(sha(proofs / (k + ".log")) == r["log"], k)
    audit = digest("".join(f"{k} {r['lean']} {r['log']} {r['reports']}\n"
                           for k, r in sorted(records)).encode())
    return dict(modules=6091, reports=21158, audit=audit, inputs=result["inputs"], records=result["records"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=(*SCOPES, "all"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", required=True, type=Path, help="path to the Lean 4.32.0 release binary")
    parser.add_argument("--mathlib", type=Path, required=True, help="built Mathlib checkout")
    parser.add_argument("--ym", type=Path, help="October Yang-Mills source root")
    parser.add_argument("--qcd", type=Path, help="November QCD root containing proof/")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    require(__debug__ and sys.version_info >= (3, 10) and sys.platform == "linux", "Linux, Python 3.10+ with assertions")
    require(0 < args.jobs <= len(os.sched_getaffinity(0)) and args.threads > 0,
            "invalid job or thread limit")
    scopes = SCOPES if args.scope == "all" else [args.scope]
    require("october" not in scopes or args.ym, "provide --ym")
    require("november" not in scopes or args.qcd, "provide --qcd")
    destination = args.output.resolve()
    require(not destination.is_relative_to(ROOT), "use new scratch space outside this repository")
    require(sha(HERE / "edits.jsonl") == "d8ce687e0cd25dfb3ae055c7e43ff6b6fe485b9e0cfa78287cb7ab4b82892f3e",
            "edit list changed")
    require(sha(HERE / "Audit.in") == "df3ce7d962ca8a8c2d44933f776012e6a925636958c5518f69920f62b706c136",
            "axiom scanner changed")
    raw, modules, stamp = inventory()
    co, banner, env = compiler(args)
    destination.mkdir(parents=True, exist_ok=False)
    print(banner, SNAPSHOTS[stamp], stamp, flush=True)
    for scope in scopes:
        out = destination / scope
        out.mkdir()
        start = time.monotonic()
        summary = ward(args, out, env) if scope == "ward" else compile_group(
            scope, args, out, co, env, modules, raw)
        require(raw == inventory()[0], "source set changed during replay")
        summary.update(compiler=banner, script=sha(HERE / "replay.py"), edits=sha(HERE / "edits.jsonl"),
                       scanner=sha(HERE / "Audit.in"), snapshot=SNAPSHOTS[stamp], raw_sources=stamp[1],
                       seconds=round(time.monotonic() - start, 3), jobs=args.jobs,
                       threads=1 if scope == "ward" else args.threads)
        write(out / "verified.json", summary)
        print("PASS", scope, json.dumps(summary, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
