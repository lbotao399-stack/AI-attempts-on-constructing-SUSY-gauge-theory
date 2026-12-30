#!/usr/bin/env python3
"""Check the ordered representatives and the all-depth energy family in one environment."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
RESEARCH = BASE.parents[1]
ROOT = RESEARCH.parents[1]
MASS = RESEARCH / "mass_gap_d01_residual_plus_transfer_20261230"
DAG = "395c63be0acfd2602b7e79d4fc3d637010c98127"
TABLE = "a718fba80a9185dc43b1c0593015c8c65c84bb753b74d8d003abd7a4dd59f2c7"
INPUTS = "d94fc40513bde5efc34c4076dc5da081fc45a4e08f4321117a41cfec06bd752b"
LOCAL = "267f1d3f936a3c12741e3e07dcfe8946be6e8cda98cf1ba0fd7a79e49a8c3dfd"
CHECKERS = {
    BASE / "verify.py": "5cdcf9725be6304b50324049ef047499648dfe86d429496067a3e34a4af57b8c",
    MASS / "inputs.py": "0b58bb553fb04fbdec6d89e04ff7a5f617b3cf72952e7e47731c5ef54e955e46",
    MASS / "verify.py": "2adace6cf23db05864c7c20a8c2155f40522fddbcc290bd2c16abbd632d2355e",
}
ENTRY = "RepresentativeCheck"
ROOTS = ("FitPartition", "PhysicalMass", "PlusCriterion", "PrefixWindow",
         "PreservedOrdering", "ScalarBridge")


def check(test, label):
    if not test:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


for helper, expected in CHECKERS.items():
    check(digest(helper.read_bytes()) == expected, "helper changed " + str(helper))
CORE = runpy.run_path(str(BASE / "verify.py"))
VERIFY = runpy.run_path(str(MASS / "verify.py"))
CAT = VERIFY["CAT"]
path = VERIFY["path"]
dump = CAT["dump"]


def sources():
    # Only GoT and the precise original proof dependencies use the old revision.
    hist, driver = CAT["historical"]()
    check(digest(dump(CAT["manifest"](hist))) == CAT["GOT_ID"], "changed GoT closure")
    texts = {k: rec[3] for k, rec in hist.items()}
    table = (HERE / "sources.tsv").read_bytes()
    check(digest(table) == TABLE, "changed source table")
    rows = [line.split("\t") for line in table.decode().splitlines()]
    check(rows == sorted(rows) and len(dict(rows)) == len(rows), "unordered source table")
    check(not set(dict(rows)) & set(texts), "duplicate historical input")
    dag = CAT["tree"](DAG)
    blobs = CAT["blobs"](dag, [p for k, p in rows if not k.startswith("SelectedSector.")])
    for name, p in rows:
        if name.startswith("SelectedSector."):
            f = (ROOT / p).resolve(strict=True)
            check(f.parent in (BASE, BASE / "Running") and f.stem == name.split(".")[1],
                  "unexpected prior source " + p)
            texts[name] = f.read_bytes()
        else:
            texts[name] = blobs[p]
    inputs = digest(dump({n: digest(data) for n, data in texts.items()}))
    print("Imported", len(texts), "modules", inputs, flush=True)
    check(inputs == INPUTS, "import manifest")
    queries = {}
    for source in sorted(HERE.glob("*.lean")):
        check(not source.is_symlink() and re.fullmatch(r"[A-Z][A-Za-z0-9]*", source.stem),
              str(source))
        m = "SelectedSector." + source.stem
        check(m not in texts, "shadowed module " + m)
        buf = source.read_bytes()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", buf.decode(), flags=re.S)
        check(not VERIFY["BANNED"].search(plain), "disallowed token in " + m)
        check(re.findall(r"^namespace (.*)", plain, re.M) == ["XuGap.SelectedSector"],
              "unexpected namespace in " + m)
        check(re.findall(r"set_option ([^\n]+)", plain) == ["maxHeartbeats 1400000"]
              and "attribute " not in plain, "unexpected directives in " + m)
        declared = ["XuGap.SelectedSector." + n for n in CORE["DECL"].findall(plain)]
        reports = re.findall(r"^#print axioms (\S+)$", plain, re.M)
        check(reports and reports == declared, "missing or extra query in " + m)
        queries[m], texts[m] = reports, buf
    own = digest(dump({n: [digest(texts[n]), q] for n, q in queries.items()}))
    print("Local", len(queries), "modules", sum(map(len, queries.values())),
          "reports", own, flush=True)
    check(own == LOCAL, "local proof manifest")
    graph = {m: CAT["project_imports"](data) for m, data in texts.items()}
    order = list(TopologicalSorter(graph).static_order())
    check(set(order) == set(texts), "missing import " + str(set(order) - set(texts)))
    roots = set(order) - {n for deps in graph.values() for n in deps}
    check(roots == {"SelectedSector." + r for r in ROOTS}, "unexpected roots " + str(roots))
    names = sum(queries.values(), [])
    check(len(names) == len(set(names)), "duplicate local roots")
    check("GapOfTheory" in texts, "GoT theorem missing")
    return texts, graph, order, queries, driver


def compiler(args):
    lean = Path(sp.check_output(["elan", "which", "lean"], text=True).strip()).resolve()
    version = sp.check_output([lean, "--version"], text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94," in version, version)
    libs = CORE["libraries"](args.project.resolve(), args.mathlib_build)
    print(version, flush=True)
    return lean, list(map(Path, libs))


def build(out, seed, lean, libs, texts, graph, order, queries, inputs_only):
    """Inherit only a source-identical transitive dependency. Local modules always rebuild."""
    selected = [m for m in order if not inputs_only or m not in queries]
    VERIFY["stage_sources"](out, {m: texts[m] for m in selected}, libs)
    for lib in libs:
        check(not (lib / (ENTRY + ".olean")).exists(), "shadowed generated entry")
    inherited, rebuilt, answers = set(), [], {}
    for m in selected:
        if seed and m not in queries and inherited.issuperset(graph[m]):
            f, obj = seed / path(m), seed / path(m, ".olean")
            if f.is_file() and f.read_bytes() == texts[m] and obj.is_file() and obj.stat().st_size:
                shutil.copyfile(obj, out / path(m, ".olean"))
                inherited.add(m)
                continue
        print("Checking", m, flush=True)
        answers.update(VERIFY["compile_one"](out, lean, libs, m, queries.get(m)))
        rebuilt.append(m)
    check(len(rebuilt) + len(inherited) == len(selected), "incomplete graph")
    print("Compiled", len(rebuilt), "inherited", len(inherited), "of", len(selected), flush=True)
    (out / "build.json").write_bytes(dump({"inherited": sorted(inherited), "rebuilt": rebuilt}))
    if inputs_only:
        print("Input objects staged only. No local or kernel verdict.", flush=True)
        return
    check(set(answers) == set(sum(queries.values(), [])), "incomplete local reports")
    (out / path(ENTRY)).write_bytes(entry_source(queries))
    joint = VERIFY["compile_one"](out, lean, libs, ENTRY, sorted(answers))
    check(joint == answers, "reports differ under joint imports")
    (out / "readings.json").write_bytes(dump(joint))
    print("PASS individual and joint reports", len(joint), digest(dump(joint)), flush=True)


def entry_source(queries):
    imports = "".join("import SelectedSector." + root + "\n" for root in ROOTS)
    return (imports + "\n" + "".join("#print axioms " + n + "\n"
                                    for n in sorted(sum(queries.values(), [])))).encode()


def program(raw, queries):
    """Retain the archived statement checks. Require each root in its precise source module."""
    txt = raw.decode()
    origins = {name: m for m, names in queries.items() for name in names}
    check(all(re.fullmatch(r"XuGap\.SelectedSector\.[A-Za-z0-9_'.]+", n) for n in origins),
          "unsupported root identifiers")
    quote = chr(96)
    pairs = ",\n    ".join("(" + quote + n + ", " + quote + origins[n] + ")" for n in sorted(origins))
    edits = [
        ("def entry := " + quote + "GapOfTheory", "def entry := " + quote + ENTRY),
        ("  let all ← closure s.info (theoremName :: literals)",
         "  let extra : List (Name × Name) := [\n    " + pairs + "]\n"
         "  for (n, expected) in extra do\n"
         "    let some m := s.origin[n]? | refuse s!\"missing root {n}\"\n"
         "    unless m == expected do refuse s!\"wrong origin {m} for {n}\"\n"
         "  for m in verified.toList do\n"
         "    unless s.modules.contains m do refuse s!\"unloaded module {m}\"\n"
         "  let all ← closure s.info (theoremName :: literals ++ extra.map Prod.fst)"),
        ("  return 0\n", '  IO.println s!"PASS {extra.length} representative roots"\n  return 0\n'),
    ]
    for old, new in edits:
        check(txt.count(old) == 1, "unexpected kernel driver text")
        txt = txt.replace(old, new)
    return txt.encode()


def replay(out, lean, libs, texts, queries, driver):
    modules = {**texts, ENTRY: entry_source(queries)}
    for m, data in modules.items():
        check((out / path(m)).read_bytes() == data, "source changed for " + m)
        check((out / path(m, ".olean")).is_file(), "missing object " + m)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        apart = root / "apart"
        for name in ("GoT.Defs", "GoT.Stmt.Root"):
            f = path(name)
            (apart / f).parent.mkdir(parents=True, exist_ok=True)
            (apart / f).write_bytes(texts[name])
            obj = f.with_suffix(".olean")
            sp.run([lean, "-j1", "--trust=0", "-o", obj, f], cwd=apart,
                   env=VERIFY["environment"]([apart, *libs]), timeout=3600, check=True)
            check((apart / obj).read_bytes() == (out / obj).read_bytes(),
                  "archived statement mismatch " + name)
        (root / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)))
        code = program(driver, queries)
        (root / "Replay.lean").write_bytes(code)
        print("Replaying the kernel closure with driver", digest(code), flush=True)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="1")
        proc = sp.run([lean, "-j1", "--run", "Replay.lean", out, apart, "modules.txt",
                       lean.parents[1] / "lib/lean", *libs], cwd=root, env=env,
                      stdout=sp.PIPE, stderr=sp.STDOUT, text=True, timeout=21600)
        print(proc.stdout, flush=True)
        check(proc.returncode == 0 and
              "the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root" in proc.stdout and
              f"PASS {sum(map(len, queries.values()))} representative roots" in proc.stdout,
              "kernel replay")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project", type=Path, default=CORE["PROJECT"])
    p.add_argument("--mathlib-build", type=Path)
    p.add_argument("--out", type=Path, help="new private build directory")
    p.add_argument("--seed", type=Path, help="your own compiled project dependencies")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true")
    mode.add_argument("--inputs-only", action="store_true")
    mode.add_argument("--replay-only", type=Path, help="kernel audit of an existing build")
    args = p.parse_args()
    texts, graph, order, queries, driver = sources()
    if args.sources_only:
        print("PASS pinned sources, reachability and declaration coverage only")
        return
    lean, libs = compiler(args)
    if args.replay_only:
        check(not args.seed and not args.out, "use --replay-only without --seed or --out")
        replay(args.replay_only.resolve(strict=True), lean, libs, texts, queries, driver)
        return
    if not args.out:
        p.error("--out must name a new directory")
    out = args.out.resolve()
    build(out, args.seed, lean, libs, texts, graph, order, queries, args.inputs_only)
    if not args.inputs_only:
        replay(out, lean, libs, texts, queries, driver)


if __name__ == "__main__":
    main()
