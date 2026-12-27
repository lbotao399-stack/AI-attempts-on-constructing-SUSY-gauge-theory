"""Build the pinned Xu modules and these additional proofs in a fresh directory.

Run inside the project's pinned Lake environment after installing Mathlib.
The output contains a log and public-theorem audit for every module.
No changes to the project's evidence or score are made.
"""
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
ROOT = HERE.parent
BASE = ROOT.parents[2] / "lean"
PINS = {
    ROOT / "verify.py": "6c482bd29b882f11acca4ff10faccc16f8edd394fd9e472b2cf37e5e14383ab6",
    BASE / "verify_lean_suite.py": "dc055ea06c347327b71376d9e7455b80049f650db55bd5c3ba311b97307ab6e6",
    ROOT / "lake-manifest.json": "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
}
IMP = re.compile(r"(?m)^[ \t]*import[ \t]+([\w.]+)[ \t]*$")
PRINT = re.compile(r"(?m)^ *#print\s+axioms\s+([\w'.]+)\s*$")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def blob(p):
    b = p.read_bytes()
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def write(p, data):
    p.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def modules(out):
    for f, h in PINS.items():
        check(sha(f) == h, f)
    v = runpy.run_path(str(ROOT / "verify.py"))
    lib = json.loads((ROOT / "evidence.json").read_bytes())["modules"]
    here = {f"LocalBounds.{p.stem}": p for p in HERE.glob("*.lean")}
    check(here and set(here).isdisjoint(lib), "proof name collision")
    proof_pins = {}
    for row in (HERE / "ProofSources.sha256").read_text().splitlines():
        h, fn = row.split()
        check(fn not in proof_pins, fn)
        proof_pins[fn] = h
    check(set(proof_pins) == {p.name for p in here.values()}, "additional module set")
    check({k for k in lib if k.startswith("XuGap.")} ==
          {"XuGap." + p.stem for p in (ROOT / "XuGap").glob("*.lean")}, "Xu module set")
    paths = {}
    for k, pin in lib.items():
        base = ROOT if k.startswith("XuGap.") else BASE
        p = base / Path(*k.split(".")).with_suffix(".lean")
        check(blob(p) == pin, f"base module {k}")
        paths[k] = (p, base)
    paths["XuGap"] = (ROOT / "XuGap.lean", ROOT)
    for k, p in here.items():
        check(sha(p) == proof_pins[p.name], f"additional module {k}")
        paths[k] = (p, ROOT)
    aggregate = out / "AllBounds.lean"
    aggregate.write_text("import XuGap\n" +
                         "".join("import " + k + "\n" for k in sorted(here)))
    paths["AllBounds"] = (aggregate, out)
    work = {}
    for k, (p, base) in paths.items():
        src = p.read_text(encoding="utf-8")
        code = v["CLEAN"](src)
        check(not v["CORE"]["FORBIDDEN_TOKENS"].search(code), f"forbidden code in {k}")
        check(not v["EXTRA"].search(re.sub(r"#print\s+axioms", "", code)), f"trust in {k}")
        imports = IMP.findall(code)
        check(len(imports) == len(re.findall(r"(?m)^ *import\s+", code)), f"import syntax {k}")
        if k in ("XuGap", "AllBounds"):
            check(not IMP.sub("", code).strip() and imports and set(imports) <= paths.keys(), k)
        deps = sorted(set(imports).intersection(paths))
        work[k] = (p, base, code, deps)
    return v, lib, work


def extra_reports(v, output, code, k):
    # Some proofs open a subnamespace before declaring a theorem. Use
    # its fully qualified name rather than inferring the whole prefix
    # from the file name. Each report must name a declaration in the file.
    decls = v["DECL"].findall(code)
    names = PRINT.findall(code)
    check(decls and len(decls) == len(names) == len(set(names)), f"declarations in {k}")
    pending = set(names)
    for name in sorted(decls, key=len, reverse=True):
        choices = sorted(full for full in pending if full.startswith("XuGap.")
                         and full.endswith("." + name))
        check(choices, f"missing report for {name} in {k}")
        pending.remove(choices[0])
    lines = re.sub(r"\n[ \t]+", " ", output).splitlines()
    check(len(lines) == len(names), f"compiler output in {k}")
    for requested, line in zip(names, lines, strict=True):
        m = v["AUDIT"].fullmatch(line)
        check(m and m[1] == requested, f"{k} {requested} unexpected report {line!r}")
        actual = set(m[2].split(", ")) if m[2] else set()
        check(actual <= v["CORE"]["ALLOWED_AXIOMS"], f"axioms of {requested}: {actual}")
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    check(args.jobs > 0 and __debug__, "use positive concurrency and enable assertions")
    out = args.directory.resolve()
    out.mkdir(parents=True)
    start = time.monotonic()
    v, lib, work = modules(out)
    lean = shutil.which("lean")
    check(lean, "expected Lean in PATH")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94" in version, version)
    dirs = []
    for f in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not f:
            continue
        p = Path(f).resolve()
        if p != (ROOT / ".lake/build/lib/lean").resolve():
            check(not any((p / q).exists() for q in
                          ["XuGap", "XuGap.olean", HERE.name, "MassGapBootstrap.olean",
                           "ChiralRootDescent.olean"]), f"project objects in {p}")
            dirs.append(str(p))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *dirs]), LEAN_NUM_THREADS="1")
    inputs = {k: {"source": sha(p), "requires": deps} for k, (p, _, _, deps) in work.items()}
    write(out / "inputs.json", inputs)
    print(version, len(lib), "base modules", len(work) - len(lib) - 2, "additional modules",
          "manifest", sha(out / "inputs.json"), flush=True)

    def build(k):
        p, base, code, _ = work[k]
        obj = (out / Path(*k.split("."))).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        log = out / (k + ".log")
        cmd = [lean, "-j1", "--trust=0", "-R", str(base), "-o", str(obj), str(p)]
        started = time.monotonic()
        r = subprocess.run(cmd, cwd=ROOT, env=env, text=True, capture_output=True, timeout=1800)
        log.write_text(r.stdout + r.stderr)
        check(r.returncode == 0 and not r.stderr.strip(), f"{k} exit {r.returncode}: "
              + log.read_text()[:960])
        check(sha(p) == inputs[k]["source"] and obj.is_file(), k)
        output = r.stdout.strip()
        if k in lib:
            names = v["audit"](output, code, k)
        elif k in ("XuGap", "AllBounds"):
            check(not output, f"unexpected message in {k}")
            names = []
        else:
            names = extra_reports(v, output, code, k)
        return dict(module=k, names=sorted(names), source=sha(p), log=sha(log), olean=sha(obj),
                    seconds=round(time.monotonic() - started, 3))

    pending, live, done, seen = set(work), {}, {}, set()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool, (out / "records.jsonl").open("w") as f:
        while pending or live:
            ready = sorted(k for k in pending if set(work[k][3]) <= done.keys())
            for k in ready[:args.jobs-len(live)]:
                pending.remove(k)
                live[pool.submit(build, k)] = k
            check(live, f"import cycle: {sorted(pending)}")
            for task in wait(live, return_when=FIRST_COMPLETED).done:
                k = live.pop(task)
                entry = task.result()
                clash = seen.intersection(entry["names"])
                check(not clash, f"duplicate reports: {clash}")
                seen.update(entry["names"])
                done[k] = entry
                print(json.dumps(entry, sort_keys=True), file=f, flush=True)
                print(len(done), k, len(entry["names"]), entry["seconds"], flush=True)
    check(set(done) == set(work), "incomplete build")
    audit = {k: [done[k][key] for key in ("source", "log", "names")] for k in sorted(done)}
    write(out / "audit.json", audit)
    added = sum(len(v["names"]) for k, v in done.items() if k.startswith("LocalBounds."))
    report = dict(modules=len(done), reports=len(seen), extra_reports=added, lean=version,
                  inputs=sha(out / "inputs.json"), audit=sha(out / "audit.json"),
                  elapsed=round(time.monotonic()-start, 3))
    write(out / "verified.json", report)
    print("PASS", json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
