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
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT.parents[2] / "lean"
# A single pair identifies a complete parent snapshot. Never mix evidence and imports from different trees.
PARENTS = {
    ("d7695f61ac068767eff86d11af8ebe5e8c051273d6ac54785f179cae80050e26",
     "26d34aa228fda153cd92ad06b61d5a3c3ec71b2a72f4318fe30900405f18b2f7"):
        "0859053e07c8f1e111c2eaa049679992c654756a",
    ("aa7d9154531872c7313ca53c11f8db4ed6b162d9d895debcbca0d65eaebc9acd",
     "ff6de07b370e78f7ad2ccfcd525c3872ef21751cefd6b1d637213d9a8a868061"):
        "8050f2740bc2237c508c00f275188c3d2c42de19",
    ("19cf77143c9ca2dc860f38f04886602edef3dd4aaf8196d958e7023b6e2705fa",
     "5772ae63b143589672bbe010cf8706017a133c1f28963a356898c0fe88a80628"):
        "17dbdaf15cb354e8a965d4e4c612d3dc08550e82",
    ("7803aa737d400959d6bdf367070fbb3548a3b7ddc04d820fc154b4d1b4caa0c9",
     "12ca6ba738491d4fd6e5a584d3e054d8b214c6200278dff2b7e4d20efb54f5c0"):
        "0dbd0f4fea2ca8d642bbb20ab43e0678c9dd2626",
    ("7b293585260ae89e432b43dc3beb1ac6fba95f2a39c0df97cf0fd0e94ba92376",
     "1e2a6d63415188effcae47c7011e00aebcafe76873a49bb6df225ede16ce246d"):
        "bf98aac1b5c48fb2550342c34fd0ada62658018c",
}
PINS = {
    ROOT / "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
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
    parent = (sha(ROOT / "evidence.json"), sha(ROOT / "XuGap.lean"))
    check(parent in PARENTS, "unknown or inconsistent parent snapshot")
    print("parent", PARENTS[parent], flush=True)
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


SCOPE = re.compile(
    r"(?m)^[ \t]*(?:noncomputable[ \t]+)?(namespace|section|end)\b"
    r"(?:[ \t]+([\w'.]+))?[ \t]*$"
)


def theorem_names(v, code, k):
    """Resolve the simple namespace and section syntax used by these files."""
    declarations = [(m.start(1), "decl", m[1]) for m in v["DECL"].finditer(code)]
    scopes = [(m.start(1), m[1], m[2]) for m in SCOPE.finditer(code)]
    stack, names = [], set()
    for _, kind, name in sorted(declarations + scopes):
        if kind == "end":
            check(stack and stack[-1][1] == name, f"unmatched end {name} in {k}")
            stack.pop()
        elif kind == "decl":
            prefix = [n for tag, n in stack if tag == "namespace"]
            full = ".".join(prefix + [name])
            check(full.startswith("XuGap.") and full not in names, f"declaration {full} in {k}")
            names.add(full)
        else:
            check(name or kind == "section", f"empty namespace in {k}")
            stack.append((kind, name))
    check(all(item == ("section", None) for item in stack), f"unclosed scope in {k}")
    return names


def extra_reports(v, output, code, k):
    declared = theorem_names(v, code, k)
    # Small also checks 72 definitions with exact, compiler-enforced
    # messages. Keep those distinct from the exported theorem reports.
    if k == "LocalBounds.Small":
        guard = re.compile(r"(?m)^#guard_msgs in\n#print axioms ([\w'.]+)$")
        checks = guard.findall(code)
        check(len(checks) == len(set(checks)) == 72 and not declared.intersection(checks),
              "guarded definition checks in Small")
        code = guard.sub("", code)
    names = PRINT.findall(code)
    check(declared and len(declared) == len(names) and declared == set(names),
          f"declarations in {k}: {sorted(declared ^ set(names))}")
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
    parser.add_argument("--threads", type=int, default=1, help="Lean worker threads per module")
    args = parser.parse_args()
    check(args.jobs > 0 and args.threads > 0 and __debug__, "use positive concurrency and enable assertions")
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
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *dirs]), LEAN_NUM_THREADS=str(args.threads))
    inputs = {k: {"source": sha(p), "requires": deps} for k, (p, _, _, deps) in work.items()}
    write(out / "inputs.json", inputs)
    print(version, len(lib), "base modules", len(work) - len(lib) - 2, "additional modules",
          "manifest", sha(out / "inputs.json"), flush=True)

    def build(k):
        p, base, code, _ = work[k]
        obj = (out / Path(*k.split("."))).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        log = out / (k + ".log")
        cmd = [lean, f"-j{args.threads}", "--trust=0", "-R", str(base), "-o", str(obj), str(p)]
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
