"""Check the signed stationary graphs and both normalized occupied factors. Python 3.11+ and Git.

A fresh build is the default. --donors accepts only the pinned object bytes.
Supply the Mathlib environment on LEAN_PATH. The output path must be new.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "62496c52042af2db01df9e668d476e93558a40d8"
MANIFEST = "f0807deaf5d0423130a13f48909b261a80d04e9ba9228a9ead8c61b9c88d315a"
NS = "XuGap.MagneticGrid.SignedCell."
REPORT = re.compile(r"'([\w'.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|partial|opaque|extern|native_decide|"
                       r"implemented_by|elab|run_tac|run_cmd)\b")
IMPORT = re.compile(r"(?m)^import[ \t]+([\w.]+)[ \t]*$")
PRINT = re.compile(r"(?m)^#print axioms[ \t]+([\w'.]+)[ \t]*$")
DECL = re.compile(r"(?m)^(?:theorem|lemma|def|abbrev|structure) ([\w'.]+)")


def check(ok, message):
    if not ok:
        raise ValueError(str(message))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(table):
    return sha(json.dumps(table, sort_keys=True, separators=(",", ":")).encode())


def write(f, data):
    f.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    return sha(f.read_bytes())


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def pinned_sources(spec):
    overrides = spec["donors"]["paths"]
    path = "n1/research/overlap_adjoint_20261205/MagneticHistory/PINNED_AUDIT.json"
    history = json.loads(git("show", BASE + ":" + path))["modules"]
    index = defaultdict(list)
    for line in git("ls-tree", "-r", BASE, "--", "n1/research", "lean").decode().splitlines():
        meta, path = line.split("\t", 1)
        if path.endswith(".lean"):
            index[Path(path).stem].append((path, meta.split()[2]))

    def fetch(name):
        stem = name.rsplit(".", 1)[-1]
        if name in overrides:
            target = overrides[name]
            found = [(p, h) for p, h in index[Path(target).stem] if p == target]
        else:
            found = index[stem]
        check(len(found) == 1, name)
        path, blob = found[0]
        source = ROOT / path
        data = source.read_bytes() if source.is_file() else b""
        if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != blob:
            data = git("cat-file", "blob", blob)
        # Match the import surface of PhysicalFields/verify_fields.py.
        if name == "XuGap":
            data = b"".join(data.splitlines(keepends=True)[:19])
            check(sha(data) == "5c5aa7bcf3eeb2ab639c279ddb6d638246a49d1d456e36af12f13579bc7106c2", name)
        # The history driver appends only the omitted dependency reports.
        extra = history.get(name, {}).get("extra", [])
        if extra:
            row = history[name]
            check(name.startswith("XuGap.") and path == row["source"] and sha(data) == row["original"], name)
            data += b"\n"
            for key in extra:
                check(key.startswith(name + ".") and re.fullmatch(r"[\w'.]+", key), key)
                data += b"#print axioms " + key.encode() + b"\n"
            check(sha(data) == row["sha256"], name)
        return path, data

    return fetch


def path_for(name, extension):
    check(re.fullmatch(r"\w+(?:\.\w+)*", name), name)
    return Path(*name.split(".")).with_suffix(extension)


def prepare(out, spec):
    fetch = pinned_sources(spec)
    local = spec["modules"]
    check(set(local) == {p.stem for p in HERE.glob("*.lean")}, "unexpected proof modules")
    check(all(re.fullmatch(r"StationarySpin[A-Za-z]+", k) for k in local), "module names")
    graph, catalog, reports, sources, public = {}, {}, {}, {}, set()
    pending = sorted(local)
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        if name in local:
            src = HERE / path_for(name, ".lean")
            check(not src.is_symlink(), src)
            data = src.read_bytes()
            check(sha(data) == local[name]["sha256"], name)
        else:
            path, data = fetch(name)
            catalog[name] = [path, sha(data)]
        body = re.sub(r"/-.*?-/|--[^\n]*", "", data.decode(), flags=re.S)
        check(not FORBIDDEN.search(body), name)
        imports = IMPORT.findall(body)
        check(len(imports) == len(re.findall(r"(?m)^\s*import\b", body)), name)
        deps = sorted({k for k in imports if k.split(".")[0] != "Mathlib"})
        graph[name] = deps
        pending.extend(deps)
        # These 72 reports are checked and consumed inside Lean by
        # the original #guard_msgs commands in LocalBounds/Small.lean.
        if name == "LocalBounds.Small":
            body, count = re.subn(r"(?m)^#guard_msgs in\n#print axioms [\w'.]+$", "", body)
            check(count == 72, name)
        names = reports[name] = PRINT.findall(body)
        check((names or name == "XuGap") and len(names) == len(set(names)), name)
        check(len(names) == len(re.findall(r"(?m)^\s*#", body)), name)
        if name in local:
            check([NS + k for k in DECL.findall(body)] == names, name)
            check(len(names) == local[name]["reports"] and not public.intersection(names), name)
            public.update(names)
        else:
            check(set(deps).isdisjoint(local), name)
        dst = out / "src" / path_for(name, ".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        sources[name] = [sha(data), imports, names]
    pin = spec["donors"]
    check(len(catalog) == pin["count"] and digest(catalog) == pin["sources"], "donor sources")
    order = list(TopologicalSorter(graph).static_order())
    query = [NS + k for k in spec["query"]]
    check(len(query) == len(set(query)) and set(query) <= public, "joint queries")
    joint = "AllStationarySpin"
    check(joint not in sources, joint)
    text = "".join("import " + k + "\n" for k in sorted(local))
    text += "".join("#print axioms " + k + "\n" for k in query)
    (out / "src" / (joint + ".lean")).write_text(text)
    reports[joint] = query
    sources[joint] = [sha(text.encode()), sorted(local), query]
    write(out / "donors.json", catalog)
    signature = write(out / "sources.json", sources)
    print("sources", len(catalog), len(local), len(public), len(query), signature, flush=True)
    return [*order, joint], catalog, reports, signature


def parse(name, data, expected, inherited):
    lines = re.sub(r"\n[ \t]+", " ", data.decode()).splitlines()
    got = []
    for line in lines:
        item = REPORT.fullmatch(line)
        check(item, (name, line))
        used = item.group(2)
        if used:
            check({a.strip() for a in used.split(",")} <= AXIOMS, (name, used))
        got.append(item.group(1))
    if inherited:
        check(len(got) == len(expected), name)
        for key, target in zip(got, expected, strict=True):
            check(key == target or key.endswith("." + target), (name, key, target))
    else:
        check(got == expected, (name, got, expected))


def replay(args):
    out = args.directory.resolve()
    out.mkdir(parents=True, exist_ok=False)
    raw = (HERE / "PINNED_AUDIT.json").read_bytes()
    check(sha(raw) == MANIFEST, "manifest")
    spec = json.loads(raw)
    check(spec["input"] == BASE, "revision")
    order, catalog, reports, signature = prepare(out, spec)
    if args.sources_only:
        return
    lib = out / "build"
    lib.mkdir()
    (out / "logs").mkdir()
    deps = [Path(s).resolve() for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    check(sum((p / "Mathlib.olean").is_file() for p in deps) == 1, "one full Mathlib on LEAN_PATH")
    for tag in {n.split(".")[0] for n in order}:
        for p in deps:
            check(not (p / tag).exists() and not (p / (tag + ".olean")).exists(), (tag, p))
    if args.donors:
        objects = {}
        for name in catalog:
            path = path_for(name, ".olean")
            src = args.donors / path
            check(src.is_file() and not src.is_symlink(), src)
            data = src.read_bytes()
            objects[name] = sha(data)
            (lib / path).parent.mkdir(parents=True, exist_ok=True)
            (lib / path).write_bytes(data)
        check(digest(objects) == spec["donors"]["objects"], "donor object digest")
        print("pinned donor objects", len(objects), flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [lib, *deps])))
    project = "n1/research/mass_gap_formal_20261227"
    toolchain = git("show", BASE + ":" + project + "/lean-toolchain")
    (out / "lean-toolchain").write_bytes(toolchain)
    version = subprocess.check_output(["lean", "--version"], cwd=out, env=env).decode().strip()
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    print(version, flush=True)
    audit = {}
    for name in order:
        if args.donors and name in catalog:
            continue
        source = out / "src" / path_for(name, ".lean")
        obj = lib / path_for(name, ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-j1", "--trust=0", "-DwarningAsError=true",
               "-R", str(out / "src"), "-o", str(obj), str(source)]
        result = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        (out / "logs" / (name + ".txt")).write_bytes(result.stdout + result.stderr)
        if result.returncode or result.stderr:
            raise RuntimeError((result.stdout + result.stderr).decode())
        parse(name, result.stdout, reports[name], name in catalog)
        if name in spec["modules"]:
            check(sha(result.stdout) == spec["modules"][name]["log"], (name, "log"))
        audit[name] = [sha(source.read_bytes()), sha(result.stdout), reports[name]]
        print("checked", name, len(reports[name]), flush=True)
    audit_id = write(out / "audit.json", audit)
    write(out / "verified.json", dict(lean=version, manifest=MANIFEST, sources=signature,
                                       audit=audit_id, reused_donors=bool(args.donors)))
    print("checked reports", sum(len(z[2]) for z in audit.values()), audit_id, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sources-only", action="store_true")
    group.add_argument("--donors", type=Path)
    replay(parser.parse_args())
