"""Verify the public source pins and audit or rebuild the centered occupation coefficients and signed tails."""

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
    result = {}
    external = 0
    for mod, digest, path in rows("upstream.tsv"):
        dest = mod.replace(".", "/") + ".lean"
        if path.startswith("project/"):
            external += 1
            require(path == "project/" + dest, path)
        if args.stock:
            root = args.stock
            if args.distinct and mod.startswith("TargetDistinctPairContacts."):
                root = args.distinct
            if args.local and mod.startswith("TargetLocalPairMass."):
                root = args.local
            if args.pairs and mod in set("Step08SelfdualDecomposition Step08PfaffianPolynomialLine Step08PfaffianRealCharge Step08GaussianPfaffianNonnormal".split()):
                root = args.pairs
            if args.contact and mod.startswith("TargetBilinearContacts."):
                root = args.contact
            if args.ward and mod.startswith("TargetWardResponse."):
                root = args.ward
            if args.bridge and (mod.startswith("TargetBareTransport.") or mod in {
                "TargetReconstruction.Bare." + n for n in
                ("Reading", "Array", "Turned", "AdjointAux1", "AdjointAux2", "Adjoint")
            }):
                root = args.bridge
            if args.force and mod.startswith("TargetForceContacts."):
                root = args.force
            if args.overlap and mod.startswith("TargetOverlapRow."):
                root = args.overlap
            if args.coeff and mod.startswith("TargetMassCoefficients."):
                root = args.coeff
            if args.centered and mod.startswith("TargetCenteredSusceptibility."):
                root = args.centered
            if args.extra and mod in {"Paper.Smooth", "Paper.Variation", "Paper.Supervariation", "Paper.Step24"}:
                root = args.extra
            src = root / dest
        elif path.startswith("project/"):
            if not args.project:
                continue
            src = args.project / dest
        else:
            src = args.repo / path
        require(hash_of(src) == digest, f"source mismatch {path}")
        require(dest not in result, dest)
        result[dest] = src
    require(external == 99 and len(result) == (503 if args.stock or args.project else 404),
            "wrong input count")
    print("Checked", len(result), "upstream sources")
    if len(result) == 404:
        print("External 99 not checked. Supply --project for the complete audit.")
    own = {}
    for line in (HERE / "MODULES.sha256").read_text().splitlines():
        digest, name = line.split()
        require(hash_of(HERE / name) == digest, name)
        require(name not in result and name not in own, name)
        own[name] = HERE / name
    require(len(own) == 23 and list(own)[-1] == "CheckOccupationCoefficients.lean", "wrong module count")
    require(set(own) == {str(p.relative_to(HERE)) for p in HERE.rglob("*.lean")},
            "unexpected Lean files")
    entries = []
    for name, file in own.items():
        s = file.read_text()
        mod = name[:-5].replace("/", ".")
        prefix = ".".join(re.findall(r"^namespace (\w+)$", s, re.M))
        for kind, decl in re.findall(r"^(theorem|def|abbrev|structure) ([^\s(:]+)", s, re.M):
            entries.append([mod, kind, prefix + "." + decl])
    require(entries == rows("declarations.tsv") and len(entries) == 84, "declaration mismatch")
    names = [r[2] for r in entries]
    require(len(set(names)) == len(names), "duplicate declaration")
    require(names == re.findall(r"^#print axioms (\S+)$", own["CheckOccupationCoefficients.lean"].read_text(), re.M),
            "query list mismatch")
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
    require(len(deps) == 503 and args.math and args.lean, "need full sources, --math and --lean")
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
    audit(names, dest / "CheckOccupationCoefficients.log")
    with (dest / "fresh.log").open("w") as log:
        subprocess.run([lean.with_name("leanchecker"), "-v", "--fresh", "CheckOccupationCoefficients"],
                       cwd=dest, stdout=log, stderr=subprocess.STDOUT, check=True, env=env)
    require("replaying CheckOccupationCoefficients with --fresh" in (dest / "fresh.log").read_text().splitlines(),
            "missing replay confirmation")
    print("Source rebuild and fresh kernel replay passed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=HERE.parents[2])
    src = p.add_mutually_exclusive_group()
    src.add_argument("--project", type=Path, help="assembled external project")
    src.add_argument("--stock", type=Path, help="assembled Lean sources, including project modules")
    p.add_argument("--distinct", type=Path, help="separate root for TargetDistinctPairContacts")
    p.add_argument("--local", type=Path, help="separate root for TargetLocalPairMass")
    p.add_argument("--pairs", type=Path, help="four Step08 dependencies from packets 103 and 104")
    p.add_argument("--contact", type=Path, help="separate root for TargetBilinearContacts")
    p.add_argument("--ward", type=Path, help="separate root for TargetWardResponse")
    p.add_argument("--bridge", type=Path, help="separate root for the nine additional bare-array modules")
    p.add_argument("--force", type=Path, help="separate root for TargetForceContacts")
    p.add_argument("--overlap", type=Path, help="separate root for TargetOverlapRow")
    p.add_argument("--coeff", type=Path, help="separate root for TargetMassCoefficients")
    p.add_argument("--centered", type=Path, help="separate root for TargetCenteredSusceptibility")
    p.add_argument("--extra", type=Path, help="separate root for the four Paper additions to --stock")
    p.add_argument("--audit", type=Path, help="output from elaborating CheckOccupationCoefficients.lean")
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
