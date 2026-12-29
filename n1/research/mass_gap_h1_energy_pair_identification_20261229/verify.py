"""Replay the energy-pair extension in a fresh Lean root, with no inherited project objects."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = HERE.parent / "mass_gap_formal_20261227"
POINT = HERE.parent / "mass_gap_h1_native_point_transfer_20261228"
BASE = "64842e009d2e15e917b1382bfa2d96f841995282"
ENTRY = "EnergyPair.Application"
LOCAL = {"Samples", "Buffer", "Density", "Pair", "Bumps", "Physical", "Control",
         "Panel", "Convergence", "Moments", "WordGram", "Criterion", "Experiments",
         "Remainder", "Surface",
         "OrderedSamples", "SignedBounds", "SignedSurface", "ExplicitTimes", "ScalarRegulators",
         "FiniteWords", "TagTables", "RegulatedSurface", "Application"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=21600)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def source_map(pinned):
    # The closure uses only the original official XuGap proof modules.
    spec = json.loads(pinned(POINT / "sources.json"))
    table = {k: ROOT / v["path"] for k, v in spec.items() if not k.startswith("D4Bridge.")}
    check({p.stem for p in HERE.glob("*.lean")} == LOCAL, "unexpected local module")
    return {**table, **{"EnergyPair." + m: HERE / (m + ".lean") for m in LOCAL}}


def stage_sources(dest):
    tree = {}
    for row in run(ROOT, "git", "ls-tree", "-r", BASE, "--", "lean", "n1/research").splitlines():
        meta, name = row.split("\t", 1)
        tree[ROOT / name] = meta.split()[2]

    def pinned(path):
        # A later research commit can add modules or replace a source table.
        # Read the historical bytes in that case, never the updated mapping.
        blob = tree[path]
        if path.is_file():
            data = path.read_bytes()
            if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == blob:
                return data
        data = subprocess.run(["git", "cat-file", "blob", blob], cwd=ROOT,
                              check=True, capture_output=True).stdout
        check(hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == blob, path)
        return data

    for file in ("lake-manifest.json", "lean-toolchain", "lakefile.toml"):
        path = PROJECT / file
        check(pinned(path) == path.read_bytes(), f"requires pinned project file {path}")
    paths = source_map(pinned)
    graph, names, external = {}, {}, set()
    queue = [ENTRY]
    while queue:
        name = queue.pop()
        if name in graph:
            continue
        path = paths[name]
        own = name.startswith("EnergyPair.")
        code = (path.read_bytes() if own else pinned(path)).decode()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected trust in {name}")
        imports = re.findall(r"(?m)^import\s+([\w.]+)", plain)
        graph[name] = [k for k in imports if k.partition(".")[0]
                       not in {"Mathlib", "Lean", "Init", "Batteries"}]
        external.update(k for k in imports if k.startswith("Mathlib."))
        queue.extend(graph[name])
        audits = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", plain)
        names[name] = {k if "." in k else name + "." + k for k in audits}
        check(audits and len(audits) == len(names[name]), f"missing or duplicate reports in {name}")
        if own:
            decl = re.findall(r"(?m)^(?:def|theorem|lemma|abbrev|structure) ([\w'.]+)", plain)
            check({"XuGap.EnergyPair." + k for k in decl} == names[name],
                  f"unaudited public declaration in {name}")
        target = dest.joinpath(*name.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(code)
    check(all("EnergyPair." + n in graph for n in LOCAL), "unreachable local module")
    check(sum(map(len, names.values())) == len(set().union(*names.values())),
          "duplicate audit across modules")
    list(TopologicalSorter(graph).static_order())
    (dest / "mathlib.txt").write_text("\n".join(sorted(external)) + "\n")
    return graph, names


def replay(dest, graph, names, jobs):
    version = run(PROJECT, "lean", "--version")
    print(version, flush=True)
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    packages = PROJECT / ".lake" / "packages"
    deps = json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]
    libs = []
    for dep in deps:
        directory = packages / dep["name"]
        check(run(directory, "git", "rev-parse", "HEAD") == dep["rev"], directory)
        lib = directory / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            for tag in {n.partition(".")[0] for n in graph}:
                check(not (lib / tag).exists() and not (lib / (tag+".olean")).exists(),
                      f"project objects in {lib}")
            libs.append(str(lib.resolve()))
    (dest / "lean-toolchain").write_bytes((PROJECT / "lean-toolchain").read_bytes())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *libs]), LEAN_NUM_THREADS="1")
    logs = dest / "reports"
    logs.mkdir()

    def build(name, expected):
        path = Path(*name.split(".")).with_suffix(".lean")
        out = run(dest, "lean", "-j1", "--trust=0", "-o", path.with_suffix(".olean"), path, env=env)
        (logs / (name + ".log")).write_text(out + "\n")
        seen = set()
        for line in re.sub(r"\n[ \t]+", " ", out).splitlines():
            match = REPORT.fullmatch(line)
            check(match, f"unexpected diagnostic {name}: {line}")
            k, used = match.groups()
            check(not used or set(used.split(", ")) <= AXIOMS, line)
            check(k not in seen, f"duplicate report {k}")
            seen.add(k)
        check(seen == expected, f"{name}: audit difference {seen ^ expected}")

    g = TopologicalSorter(graph)
    g.prepare()
    tasks = {}
    done = 0
    with ThreadPoolExecutor(jobs) as pool:
        while g.is_active():
            for name in g.get_ready():
                tasks[pool.submit(build, name, names[name])] = name
            for task in wait(tasks, return_when=FIRST_COMPLETED).done:
                task.result()
                m = tasks.pop(task)
                g.done(m)
                done += 1
                if done % 20 == 0 or m.startswith("EnergyPair."):
                    print(done, m, flush=True)
    public = set().union(*(names["EnergyPair." + n] for n in LOCAL))
    (dest / "PublicCheck.lean").write_text("import " + ENTRY + "\n" + "".join(
        f"#print axioms {k}\n" for k in sorted(public)))
    build("PublicCheck", public)
    print(f"PASS {done} modules, {sum(map(len,names.values()))} distinct reports, "
          f"{len(public)} public declarations rechecked from one import")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--out", type=Path, help="new directory for staged Lean sources and reports")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    check(args.jobs > 0, "jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="energy-pair-") as tmp:
        dest = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            dest.mkdir()
        graph, names = stage_sources(dest)
        print(f"Sources OK: {len(graph)} modules, {sum(map(len,names.values()))} public reports",
              flush=True)
        if not args.sources_only:
            replay(dest, graph, names, args.jobs)


if __name__ == "__main__":
    main()
