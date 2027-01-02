"""Verify TargetWardSubspace (7 modules + Check, 6 type checks, 49 axiom queries) from 143b02dca0fe8ce575dfdce06e28e3d7daddbf3b + Paper.SmearedWard (2f7ea5f5a2d2d250825c5a08d88922b54c93a543) in a fresh directory with Lean 4.32.0."""
import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp

ROOT = Path(__file__).resolve().parent
MANIFEST = "2c32ca7d3b2db65caaac6a0503c8ee4e492f5f4db56986af4360092634b6c5fb"
MATHLIB = "015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd"
EXPLICIT = "0416f2d1e63959f1ba9b2e807162cb2ac1aef8f6a124fb8b5a1e28706d6ae712"
OFFICIAL = "Paper.TargetTests"
LOCAL = "TargetWardSubspace."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    data = path.read_bytes()
    check(digest(data) == expected, f"source mismatch for {path}")
    return data


def explicit(data):
    # Use explicit vector entries in two simp calls of Paper.TargetTests.
    lines = data.decode().splitlines(keepends=True)
    for i in (97, 240):
        lines[i] = lines[i].replace("simp [sigma,pauli",
            "simp [-cons_val,sigma,pauli,cons_val_zero,cons_val_one,cons_val_two,cons_val_three")
    modified = "".join(lines).encode()
    check(digest(modified) == EXPLICIT, "unexpected explicit-entry source")
    return modified


def sources(args):
    text = {}
    pinned = checked(ROOT / "SHA256SUMS", MANIFEST)
    for line in pinned.decode().splitlines():
        expected, path = line.split("  ")
        data = checked(ROOT / path, expected)
        if path.endswith(".lean"):
            text[path[:-5].replace("/", ".")] = data
    names = [r.split("\t")[1] for r in (ROOT / "declarations.tsv").read_text().splitlines()]
    check(len(text) == 8 and len(set(names)) == len(names) == 49, "local inventory")
    text["Check"] += "".join(f"\n#print axioms {s}\n" for s in names).encode()
    for row in (ROOT / "upstream.tsv").read_text().splitlines():
        name, expected, path = row.split("\t")[:3]
        base, subpath = path.split("/", 1)
        folder = {"project": args.project, "research": args.research}[base]
        check(name not in text, f"module collision {name}")
        if folder is not None:
            data = checked(folder / subpath, expected)
            if name == OFFICIAL and args.explicit_entries:
                data = explicit(data)
            text[name] = data
    print(len(text), "sources checked, including Check.lean, with", len(names), "queries", flush=True)
    if not (args.project and args.research):
        check(args.sources_only, "--research and --project are required to build")
        print("Only supplied trees were checked. Supply --research and --project to check all inputs.")
        return
    check(len(text) == 216, "combined inventory")
    check(OFFICIAL in text, "missing Paper.TargetTests")
    graph = {}
    for name, data in text.items():
        clean = re.sub(r"/-.*?-/", " ", data.decode(), flags=re.S)
        clean = re.sub(r"--.*", "", clean)
        imports = re.findall(
            r"(?m)^[ \t]*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", clean)
        graph[name] = {m for m in imports if m.split(".")[0] not in ("Mathlib", "Batteries")}
        check(graph[name] <= text.keys(), f"missing imports {graph[name] - text.keys()}")
    reachable = set()
    todo = ["Check"]
    while todo:
        m = todo.pop()
        if m not in reachable:
            reachable.add(m)
            todo.extend(graph[m])
    check(reachable == text.keys(), "module outside root closure")
    return text, graph, names


def queries(log, expected):
    found = set()
    pat = r"(?m)^'(.+?)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$"
    for name, axioms in re.findall(pat, log):
        check(name not in found, f"duplicate answer {name}")
        check({x.strip() for x in axioms.split(",") if x.strip()} <= ALLOWED,
              f"unexpected axiom for {name}")
        found.add(name)
    check(found == set(expected), f"missing or extra responses {found ^ set(expected)}")


def build(args, text, graph, names):
    check(args.mathlib and args.out and args.jobs > 0, "set --mathlib, --out and positive --jobs")
    lean = shutil.which(args.lean)
    check(lean, "Lean binary missing")
    binary = Path(lean).absolute()
    version = sp.check_output([binary, "--version"], text=True)
    check("version 4.32.0," in version and "8c9756b28d64" in version, version)
    root = args.mathlib.resolve()
    checked(root / "lake-manifest.json", MATHLIB)
    libs = [root / ".lake/build/lib/lean", *sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    check((libs[0] / "Mathlib.olean").is_file(), "full Mathlib cache required")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    logs = out / "logs"
    logs.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out] + libs)),
               LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1",
               PATH=str(binary.parent) + os.pathsep + os.environ["PATH"])
    files = {}
    for name, data in text.items():
        src = Path(*name.split(".")).with_suffix(".lean")
        files[name] = src
        (out / src).parent.mkdir(exist_ok=True, parents=True)
        (out / src).write_bytes(data)

    def run(cmd, key, settings):
        path = logs / (key + ".log")
        with path.open("w") as f:
            ret = sp.run(cmd, cwd=out, env=settings, stdout=f, stderr=sp.STDOUT)
        result = path.read_text()
        check(ret.returncode == 0 and not re.search(r"declaration uses .sorry.|error:", result),
              f"{key} failed, see {path}\n{result[-900:]}")
        return result

    def replay(module, fresh=False):
        opts = ["--fresh"] if fresh else []
        log = run(["leanchecker", "-v", *opts, module], "kernel-" + module, env)
        expected_line = f"replaying {module} with --fresh" if fresh else f"replaying {module}"
        check("PANIC" not in log and expected_line in log, f"kernel replay {module}")
        return log

    def compile_one(module):
        src = files[module]
        cmd = [binary, "-j1", "--trust=0"]
        if module.startswith(("Paper.", "YM.")):
            cmd.append("-DautoImplicit=false")
        if module == "Check" or module.startswith(LOCAL):
            cmd.append("-DwarningAsError=true")
        settings = env.copy()
        if module == OFFICIAL and not args.explicit_entries:
            # Keep the stock tool behavior for this one upstream test module.
            # Always check its declarations again with the kernel.
            settings.pop("LEAN_ABORT_ON_PANIC")
        log = run(cmd + ["-o", src.with_suffix(".olean"), src], module, settings)
        if "PANIC" in log:
            messages = [line for line in log.splitlines() if "PANIC" in line]
            check(module == OFFICIAL and not args.explicit_entries and all(
                re.fullmatch(r"PANIC at Lean.Expr.app(?:Arg|Fn)! Lean.Expr:9(?:33|37):15: application expected", m)
                for m in messages), f"unexpected panic in {module}")
            print("Upstream Paper.TargetTests simplifier diagnostics:", len(messages), flush=True)
        if module == OFFICIAL:
            replay(module)
        if module == "Check":
            queries(log, names)

    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    active = {}
    done = 0
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        while order.is_active():
            for module in order.get_ready():
                active[pool.submit(compile_one, module)] = module
            for future in cf.wait(active, return_when=cf.FIRST_COMPLETED).done:
                future.result()
                name = active.pop(future)
                order.done(name)
                done += 1
                print(done, name, flush=True)
    if args.fresh:
        replay("Check", True)
    else:
        log = replay("TargetWardSubspace")
        check(set(re.findall(r"(?m)^replaying (\S+)$", log)) ==
              {m for m in text if m.startswith(LOCAL)}, "wrong local replay list")
        replay("Check")
    receipt = []
    for file in sorted(out.rglob("*")):
        if file.is_file():
            receipt.append(f"{digest(file.read_bytes())}  {file.relative_to(out)}\n")
    (out / "SHA256SUMS").write_text("".join(receipt))
    print("PASS", done, "modules including the client, 6 type checks,", len(names),
          "axiom queries, replay", "fresh" if args.fresh else "local", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources-only", action="store_true")
    p.add_argument("--explicit-entries", action="store_true")
    p.add_argument("--fresh", action="store_true")
    p.add_argument("--lean", default="lean")
    p.add_argument("--jobs", type=int, default=4)
    for name in ("research", "project", "mathlib", "out"):
        p.add_argument("--" + name, type=Path)
    args = p.parse_args()
    data = sources(args)
    if not args.sources_only:
        build(args, *data)


if __name__ == "__main__":
    main()
