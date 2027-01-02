#!/usr/bin/env python3
"""Check the exact selected-sector dependency closure and replay its Lean proofs."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
ROOT = RESEARCH.parents[1]
PROJECT = RESEARCH / "mass_gap_formal_20261227"
DONOR = "ef083efa9c08d5c0c2d8f20c0bf998b4bed200af"
ROSTER = "f687604407277130d4df6f0cdd202b785987d886ada6a8c5893c053d6817ba6b"
LOCAL = "0da06eb6f075e8b70b911a44ed306d6c1e29163f90052cbd3c13b0c6735800c6"
CHECKER = RESEARCH / "mass_gap_h1_native_point_transfer_20261228/verify.py"
AUDITOR = "b28a57f1b7c5b5129cc742301b12580613c143301178e5212132a6f553992da1"
LOCK = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
ROOTS = ("LargeHistory", "MagneticSelection", "ScalarLimit", "SiteSigns")
COUNTS = (408, 1862, 3293, 12585)
EXTERNAL = {"Mathlib", "Lean", "Init", "Batteries", "Std", "Qq", "Aesop"}
DECL = re.compile(r"(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|class|instance) ([\w.']+)")
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b")
# Exact historical information messages on the unchanged donor sources.
INFO = {
    "XuGap.ActualU2GWAlgebra": ("d648fd4882b4ecd0b2ba3d5630724783ed12e7c8bad6d7fcff081899f4b26bf3", 1),
    "XuGap.ActualFarGridScalarLimit": ("815405fe11fefba0f04fce04fc68af751f2c82088ccfcd03720d41ac81c42ec0", 1),
    "XuGap.ActualSectorsPolarization": ("74a9965cd2d518124d2c908fe02185a65b4f93537fed5efdd23c675de4c27d93", 1),
    "XuGap.NativeOriginalB7PhysicalParts948": ("f2b4ca5f8494e3b3dc4d86535c9ea3c14005397f6519d2266d0594e677441115", 2),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def git(*args, cwd=ROOT):
    return subprocess.check_output(["git", *args], cwd=cwd)


def donor_sources():
    table = (HERE / "donors.tsv").read_bytes()
    require(digest(table) == ROSTER, "changed donor list")
    entries = [line.split("\t") for line in table.decode().splitlines()]
    require(len(dict(entries)) == len(entries) and entries == sorted(entries), "donor roster")
    # Read Git objects at the named revision even on a newer checkout.
    tree = {}
    for line in git("ls-tree", "-r", DONOR, "--", "n1/research", "lean").decode().splitlines():
        meta, path = line.split("\t", 1)
        mode, kind, key = meta.split()
        if kind == "blob" and mode == "100644" and path.endswith(".lean"):
            tree[path] = key
    result = {}
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for name, path in entries:
            oid = tree[path]
            proc.stdin.write((oid + "\n").encode())
            proc.stdin.flush()
            key, kind, size = proc.stdout.readline().decode().split()
            require((key, kind) == (oid, "blob"), "missing donor " + path)
            data = proc.stdout.read(int(size))
            require(len(data) == int(size) and proc.stdout.read(1) == b"\n", "short read " + name)
            result[name] = (path, data)
        proc.stdin.close()
        require(proc.wait() == 0, "git cat-file")
    return result


def sources():
    require(digest(CHECKER.read_bytes()) == AUDITOR, "changed audit implementation")
    require(digest((PROJECT / "lake-manifest.json").read_bytes()) == LOCK, "changed package lock")
    audit = runpy.run_path(str(CHECKER))
    files = donor_sources()
    own = {"SelectedSector." + f.stem: f for f in HERE.glob("*.lean")}
    require(not (own.keys() & files.keys()), "overlapping namespaces")
    local = "".join(f"{m}\t{digest(own[m].read_bytes())}\n" for m in sorted(own))
    require(digest(local.encode()) == LOCAL, "changed selected-sector sources")
    files.update({m: (str(f.relative_to(ROOT)), f.read_bytes()) for m, f in own.items()})
    graph, reports, names = {}, {}, set()
    for m, (_, data) in files.items():
        require(re.fullmatch(r"[\w.]+", m) and ".." not in m, m)
        code = data.decode()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        require(not FORBIDDEN.search(plain), "forbidden declaration or tactic " + m)
        require(audit["build_input"](m, data) == data, "unexpected rewrite " + m)
        imports = re.findall(r"(?m)^import\s+([\w.]+)", plain)
        graph[m] = [x for x in imports if x.partition(".")[0] not in EXTERNAL]
        require(all(x in files for x in graph[m]), f"unresolved import in {m}")
        printed = audit["printed_names"](m, code, audit["PRINT"].findall(code))
        if m in own:
            declared = {"XuGap.SelectedSector." + x for x in DECL.findall(plain)}
            require(printed and printed == declared, f"report coverage {m}: {declared ^ printed}")
        require(not (names & printed), f"duplicate audits in {m}")
        reports[m] = printed
        names.update(printed)
    roots = set(files) - {j for deps in graph.values() for j in deps}
    require(roots == {"SelectedSector." + r for r in ROOTS}, f"unexpected roots {roots}")
    order = tuple(TopologicalSorter(graph).static_order())
    counts = (len(own), sum(len(reports[m]) for m in own), len(order), len(names))
    require(counts == COUNTS, f"source or report count changed: {counts}")
    require(INFO.keys() <= files.keys(), "stale information messages")
    print(f"PASS {counts[0]} local modules / {counts[1]} reports, "
          f"{counts[2]} reachable modules / {counts[3]} unique reports.", flush=True)
    return audit, files, graph, reports, order


def check(audit, m, data, expected):
    if m in INFO:
        pin, count = INFO[m]
        line = b"Try this: abel_nf\n" if m == "XuGap.ActualU2GWAlgebra" else b"Try this: ring_nf\n"
        require(digest(data) == pin and data.count(line) == count, "unexpected output " + m)
        data = data.replace(line, b"")
    audit["check_report"](data.decode(), expected, m)


def libraries(project, mathlib_build):
    manifest = (project / "lake-manifest.json").read_bytes()
    require(digest(manifest) == LOCK, "dependency checkout uses another lock")
    libs = []
    for item in json.loads(manifest)["packages"]:
        name, rev = item["name"], item["rev"]
        repo = (project / ".lake/packages" / name).resolve(strict=True)
        require(git("rev-parse", "HEAD", cwd=repo).decode().strip() == rev, name)
        lib = repo / ".lake/build/lib/lean"
        if mathlib_build is not None:
            if name == "mathlib":
                require((mathlib_build / "Mathlib").resolve(strict=True) == repo / "Mathlib",
                        "alternate Mathlib tree must link the pinned source")
                lib = mathlib_build / ".lake/build/lib/lean"
            else:
                cached = mathlib_build / ".lake/packages" / name / ".lake/build/lib/lean"
                if cached.is_dir():
                    for obj in lib.rglob("*.olean"):
                        require(obj.read_bytes() == (cached / obj.relative_to(lib)).read_bytes(),
                                "changed package object " + str(obj))
                    lib = cached
        if name == "mathlib":
            require((lib / "Mathlib.olean").is_file(), "build the pinned full Mathlib library")
        prefixes = {line.partition("\t")[0].partition(".")[0]
                    for line in (HERE / "donors.tsv").read_text().splitlines()}
        for prefix in sorted(prefixes | {"SelectedSector", "JointCheck"}):
            require(not (lib / prefix).exists() and not (lib / (prefix + ".olean")).exists(),
                    f"project object in external library {lib}")
        libs.append(str(lib))
    return libs


def run_lean(stage, env, cmd):
    proc = subprocess.run(["lean", *cmd], cwd=stage, env=env, capture_output=True)
    if proc.returncode != 0 or proc.stderr:
        raise RuntimeError(f"{cmd}: {proc.returncode}\n{proc.stderr.decode()}\n"
                           f"{proc.stdout.decode()[:4000]}")
    return proc.stdout


def stage_source(stage, m, data):
    source = Path(*m.split(".")).with_suffix(".lean")
    path = stage / source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return source


def specification(files, graph, reports, order, version):
    keys = {}
    for m in order:
        path, data = files[m]
        entry = dict(path=path, sha256=digest(data), prints=len(reports[m]), imports=graph[m])
        payload = [version, LOCK, entry, [keys[x] for x in graph[m]]]
        keys[m] = digest(json.dumps(payload, sort_keys=True).encode())
    return keys


def joint_reports(stage, env, flags, audit, names, resume, closure):
    # A single file with over 11,000 commands overflowed the Lean 4.19
    # stack on macOS. Each batch imports the *entire* assembled theory.
    prelude = "".join(f"import SelectedSector.{m}\n" for m in ROOTS)
    ordered = sorted(names)
    results = []
    logs = stage / "reports"
    opts = [*flags, "-s65536", "-DElab.async=false"]
    for start in range(0, len(ordered), 384):
        batch = ordered[start:start + 384]
        text = prelude + "".join(f"#print axioms {x}\n" for x in batch)
        # Only reuse reports from the user's own interrupted replay, with the
        # exact same import closure, compiler, flags and sequence of commands.
        key = digest(json.dumps([closure, opts, text]).encode())
        log = logs / f"JointCheck-{start}.log"
        cert = logs / f"JointCheck-{start}.cert"
        reused = (resume and log.is_file() and cert.is_file() and
                  cert.read_text() == key + digest(log.read_bytes()))
        if reused:
            data = log.read_bytes()
        else:
            joint = stage_source(stage, "JointCheck", text.encode())
            data = run_lean(stage, env, [*opts, str(joint)])
        check(audit, "JointCheck", data, set(batch))
        if not reused:
            log.write_bytes(data)
            cert.write_text(key + digest(data))
        results.append(data)
        state = "resumed" if reused else "checked"
        print(f"Joint {start + len(batch)}/{len(ordered)} reports ({state})", flush=True)
    result = b"".join(results)
    check(audit, "JointCheck", result, names)
    return result


def replay(stage, deps, resume, audit, files, graph, reports, order):
    logs = stage / "reports"
    logs.mkdir(exist_ok=resume)
    (stage / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *deps]), LEAN_NUM_THREADS="1")
    version = run_lean(stage, env, ["--version"]).decode().strip()
    print(version, flush=True)
    require("version 4.19.0," in version and "commit 6caaee842e94" in version, "wrong Lean")
    keys = specification(files, graph, reports, order, version)
    flags = ["-j1", "--trust=0", "-DwarningAsError=true"]
    rebuilt = 0
    for n, m in enumerate(order, 1):
        src = stage_source(stage, m, files[m][1])
        obj = src.with_suffix(".olean")
        log, cert = logs / (m + ".log"), logs / (m + ".cert")
        if (resume and log.is_file() and cert.is_file() and (stage / obj).is_file() and
                cert.read_text() == keys[m] + digest(log.read_bytes()) + digest((stage / obj).read_bytes())):
            check(audit, m, log.read_bytes(), reports[m])
        else:
            data = run_lean(stage, env, [*flags, "-o", str(obj), str(src)])
            check(audit, m, data, reports[m])
            log.write_bytes(data)
            cert.write_text(keys[m] + digest(data) + digest((stage / obj).read_bytes()))
            rebuilt += 1
        if n % 20 == 0 or n == len(order):
            print(f"{n}/{len(order)} {m} ({rebuilt} built in this invocation)", flush=True)
    names = set().union(*reports.values())
    closure = digest(json.dumps([(m, (logs / (m + ".cert")).read_text())
                                 for m in sorted(order)]).encode())
    result = joint_reports(stage, env, flags, audit, names, resume, closure)
    (logs / "JointCheck.log").write_bytes(result)
    print(f"PASS {len(order)} modules, {len(names)} individual + {len(names)} joint axiom "
          f"reports. Joint report SHA-256 {digest(result)}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--project", type=Path, default=PROJECT, help="pinned Lake dependency checkout")
    parser.add_argument("--mathlib-build", type=Path, help="optional separate build of the same Mathlib")
    parser.add_argument("--stage", type=Path, help="new private scratch directory for retaining results")
    parser.add_argument("--resume", action="store_true", help="reuse only your own interrupted stage")
    args = parser.parse_args()
    if args.resume and not args.stage:
        parser.error("--resume requires --stage")
    inputs = sources()
    if args.sources_only:
        return
    deps = libraries(args.project.resolve(), args.mathlib_build)
    if args.stage:
        stage = args.stage.resolve()
        require(ROOT != stage and ROOT not in stage.parents, "stage outside the repository")
        if args.resume:
            require((stage / "reports").is_dir(), "no previous reports")
        else:
            stage.mkdir(parents=True)
        replay(stage, deps, args.resume, *inputs)
    else:
        with tempfile.TemporaryDirectory(prefix="selected-") as tmp:
            replay(Path(tmp), deps, False, *inputs)


if __name__ == "__main__":
    main()
