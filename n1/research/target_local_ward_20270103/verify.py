"""Verify the public source pins and audit or rebuild the local gauge identities and the loop test."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
VERSION = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
MANIFEST = "015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd"
PERMITTED = {"Classical.choice", "propext", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def hash_of(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def rows(name):
    return [line.split("\t") for line in (HERE / name).read_text().splitlines()]


def sources(args):
    require(hash_of(HERE / "upstream.tsv") == "69dd71e792497af3f7fb76e50daae067a9b0aa87d46f39aca9af164bc5bcd3f2", "changed donor list")
    require(hash_of(HERE / "MODULES.sha256") == "5848345c2af98095d59a479db648acc2432917b20edb49a15e8f76bc6addaf41", "changed module manifest")
    result = {}
    project = args.stock or args.project
    for mod, digest, path in rows("upstream.tsv"):
        dest = mod.replace(".", "/") + ".lean"
        require(path == "project/" + dest and ".." not in Path(path).parts, path)
        require(dest not in result, dest)
        if project:
            src = project / dest
            require(hash_of(src) == digest, f"source mismatch {path}")
            result[dest] = src
    require(len(result) == (89 if project else 0), "wrong input count")
    if project:
        print("Checked 89 upstream sources")
    else:
        print("89 external inputs not checked. Supply --project for a complete audit.")
    own = {}
    for line in (HERE / "MODULES.sha256").read_text().splitlines():
        digest, name = line.split()
        require(hash_of(HERE / name) == digest, name)
        require(name not in result and name not in own and re.fullmatch(r"(TargetLocalWard/[A-Za-z0-9_]+|CheckLocalWard)\.lean", name), name)
        own[name] = HERE / name
    require(len(own) == 46 and list(own)[-1] == "CheckLocalWard.lean", "wrong module count")
    require(set(own) == {str(p.relative_to(HERE)) for p in HERE.rglob("*.lean")},
            "unexpected Lean files")
    entries = []
    for name, file in own.items():
        s = file.read_text()
        mod = name[:-5].replace("/", ".")
        scope = []
        for line in s.splitlines():
            if m := re.match(r"^namespace (\S+)", line):
                scope.append(m[1])
            elif m := re.match(r"^end (\S+)", line):
                require(scope and scope.pop() == m[1], mod)
            elif m := re.match(r"^(?:@\[.*?\] )?(?:noncomputable )?(theorem|def|abbrev|inductive|structure|lemma) ([^\s(:]+)", line):
                entries.append([mod, m[1], ".".join(scope + [m[2]])])
        require(not scope, mod)
    require(entries == rows("declarations.tsv") and len(entries) == 191, "declaration mismatch")
    names = [r[2] for r in entries]
    require(len(set(names)) == len(names), "duplicate declaration")
    require(names == re.findall(r"^#print axioms (\S+)$", own["CheckLocalWard.lean"].read_text(), re.M),
            "query list mismatch")
    for listing, group, count in (("upstream-objects.sha256", rows("upstream.tsv"), 89),
                                  ("outputs.sha256", own, 46)):
        objects = (HERE / listing).read_text().splitlines()
        mods = ([r[0].replace(".", "/") + ".olean" for r in group]
                if listing.startswith("upstream") else [n[:-5] + ".olean" for n in group])
        require(len(objects) == count and all(
            re.fullmatch(r"[a-f0-9]{64}  " + re.escape(name), line)
            for name, line in zip(mods, objects)), listing)
    return result, own, names


def audit(name_list, path):
    out = {}
    for line in path.read_text().replace(",\n ", ", ").splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        require(m is not None, f"unexpected output {line}")
        key, ax = m.groups()
        deps = sorted(ax.split(", ") if ax else [])
        require(key not in out and set(deps) <= PERMITTED, line)
        out[key] = deps
    require(list(out) == name_list, "unexpected axiom query order")
    require(out == json.loads((HERE / "axioms.json").read_text()), "axiom mismatch")
    print("Matched", len(out), "axiom reports")


def rebuild(args, deps, own, names):
    require(len(deps) == 89 and args.math and args.lean, "need full sources, --math and --lean")
    lean = args.lean.resolve()
    version = subprocess.check_output([lean, "--version"], text=True)
    require("4.32.0" in version and VERSION in version, version)
    math = args.math.resolve()
    require(hash_of(math / "lake-manifest.json") == MANIFEST, "Mathlib manifest mismatch")
    roots = [math] + sorted((math / ".lake/packages").glob("*"))
    libs = [p / ".lake/build/lib/lean" for p in roots if (p / ".lake/build/lib/lean").is_dir()]
    dest = args.rebuild.resolve()
    dest.mkdir()  # refuse existing output, including any old .olean files
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dest] + libs)),
               LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1", CUDA_VISIBLE_DEVICES="",
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    for f, src in {**deps, **own}.items():
        dst = dest / f
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dst)
        flags = ["-DwarningAsError=true"] if f in own else []
        with dst.with_suffix(".log").open("w") as log:
            subprocess.run([lean, "-j1", "--trust=0", *flags, "-o", f[:-5] + ".olean", f],
                           cwd=dest, stdout=log, stderr=subprocess.STDOUT, check=True, env=env)
    audit(names, dest / "CheckLocalWard.log")
    with (dest / "fresh.log").open("w") as log:
        subprocess.run([lean.with_name("leanchecker"), "-v", "--fresh", "CheckLocalWard"],
                       cwd=dest, stdout=log, stderr=subprocess.STDOUT, check=True, env=env)
    require("replaying CheckLocalWard with --fresh" in (dest / "fresh.log").read_text().splitlines(),
            "missing replay confirmation")
    print("Source rebuild and fresh kernel replay passed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=HERE.parents[2])
    p.add_argument("--project", type=Path, help="assembled formal project tree for the 89 external imports")
    p.add_argument("--stock", type=Path, help="preassembled project sources for a pin audit")
    p.add_argument("--audit", type=Path, help="output from elaborating CheckLocalWard.lean")
    p.add_argument("--rebuild", type=Path, help="new output directory for a full rebuild")
    p.add_argument("--math", type=Path, help="Mathlib with its dependencies built")
    p.add_argument("--lean", type=Path, help="absolute path to the actual Lean binary")
    args = p.parse_args()
    deps, own, names = sources(args)
    saved = json.loads((HERE / "axioms.json").read_text())
    require(set(saved) == set(names) and all(set(row) <= PERMITTED for row in saved.values()),
            "bad saved audit")
    print("Checked", len(own), "packet files and", len(names), "named declarations")
    if args.audit:
        audit(names, args.audit)
    if args.rebuild:
        rebuild(args, deps, own, names)


if __name__ == "__main__":
    main()
