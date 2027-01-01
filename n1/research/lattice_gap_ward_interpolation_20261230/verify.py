#!/usr/bin/env python3
"""Focused, source-only Lean replay. Run from mass_gap_formal_20261227.

The inputs are the original project sources. sources.json lists full-file
hashes and, for excerpts, inclusive 1-based line ranges. Keep declarations
and their proofs together. Only imports, section scope and diagnostics
are handled by the bundler. No prebuilt project objects are used.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = {
    "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "lakefile.toml": "2027a486dc8f07ee072bb6ddbd7e7e6df828639df2db9a9710e2bd999b140b46",
    "lake-manifest.json": "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
OUR = {
    "Core": "Pivots Sharp Lift Tail Vacuum Finite Limits Classes Reconstruction Affine",
    "Weights": "Spanning Readout SixToSeven",
    "Bridge": "Ordered Half OrderedParity OddWindow Reduction Candidates",
    "Physical": "TwoColumns",
    "Canonical": "Canonical",
    "Relative": "Relative",
}
IMPORTS = {
    "Core": [], "SU2": [], "Labels": ["SU2"], "Weights": ["Core", "Labels"],
    "Vac1": ["SU2"], "Vac2": ["Vac1"], "Vac3": ["Vac2"],
    "Vac4": ["Vac3"], "Vac5": ["Vac4"],
    "Space": ["Labels", "Vac5"], "Reflection": ["Space"],
    "OrderedData": ["Reflection"], "Bridge": ["Weights", "OrderedData"],
    "Physical": ["Bridge"],
    "Canonical": ["Physical"],
    "Relative": ["Canonical"],
}
EXTRA = {
    "Canonical": [
        "LatticeSymm.act_mul", "LatticeGap.FilledWeightSevenHalves.originalSVector",
        "LatticeGap.FilledWeightSevenHalves.originalTVector",
        "LatticeGap.FilledWeightSevenHalves.originalSTReading",
    ],
    "Physical": ["LatticeSymm.pair_dim", "LatticeSymm.current",
                 "LatticeSymm.current_dim", "LatticeSymm.names"],
    "Labels": ["MassLift.six", "LatticeGap.FilledWeightSevenHalves.current_mem"],
    "Space": ["LatticeMap.vacuumNonzero"],
    "Reflection": ["LatticeDag.Symmetry.lpar_dim", "LatticeDag.Symmetry.lrefl_dim"],
    "OrderedData": [
        "LatticeDag.Ordered.good_word", "LatticeDag.Ordered.corrAO_nil",
        "LatticeDag.Ordered.corrAO_single", "LatticeDag.Ordered.fieldAO_add",
        "LatticeDag.Ordered.fieldAO_smul", "LatticeDag.Ordered.WardBesideHalf",
        "LatticeDag.Action.NameDims", "LatticeDag.Construct.MirrorList",
        "PairedWords.order_parity", "LatticeDag.OneMap.expect_obsPar",
    ],
}


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pinned(path, sha):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    check(digest(data) == sha, f"hash mismatch: {path}")
    return data.decode("utf-8")


def environment():
    for name, sha in PROJECT.items():
        pinned(Path(name), sha)
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    check("version 4.19.0," in version, "wrong Lean")
    libs = []
    for dep in json.loads(Path("lake-manifest.json").read_bytes())["packages"]:
        pkg = Path(".lake/packages") / dep["name"]
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=pkg, text=True).strip()
        check(head == dep["rev"], f"revision mismatch: {pkg}")
        lib = (pkg / ".lake/build/lib/lean").resolve()
        if lib.is_dir():
            libs.append(lib)
    check(any((x / "Mathlib.olean").is_file() for x in libs), "run lake exe cache get")
    return lean, libs


def fragment(root, spec):
    source = pinned(root / spec["path"], spec["sha256"])
    if "lines" in spec:
        lines = source.split("\n")
        ranges = spec["lines"]
        check(all(1 <= lo <= hi <= len(lines) for lo, hi in ranges), spec["path"])
        source = "\n".join("\n".join(lines[lo-1:hi]) for lo, hi in ranges)
    for key in ("open", "close"):
        for cmd in spec.get(key, "").splitlines():
            check(cmd == "variable {n : ℕ} [NeZero n]" or
                  re.fullmatch(r"(?:noncomputable section|(?:namespace|open|end)(?: [\w.]+)*)", cmd),
                  f"bad scope command {cmd}")
    return "\n".join([spec.get("open", ""), source, spec.get("close", "")])


def our_source(module):
    text = (HERE / "WardInterpolation" / (module + ".lean")).read_text(encoding="utf-8")
    ns = re.findall(r"^namespace ([\w.]+)$", text, re.M)
    check(len(ns) == 1, f"expected one namespace in {module}")
    names = re.findall(r"^(?:@\[[^\]]+\] )?(?:theorem|lemma|def|instance|structure|abbrev) ([\w'.]+)",
                       text, re.M)
    check(names, f"no targets in {module}")
    return text, [f"{ns[0]}.{n}" for n in names]


def bundle(group, plan, root):
    sources, audit = [], list(EXTRA.get(group, []))
    for s in plan.get(group, []):
        sources.append((s["path"], fragment(root, s)))
    for module in OUR.get(group, "").split():
        text, names = our_source(module)
        sources.append((module, text))
        audit.extend(names)
    check(sources, f"no sources for {group}")
    imports = [f"import WardCheck.{g}" for g in IMPORTS[group]]
    bodies = []
    for name, source in sources:
        imports += re.findall(r"^import Mathlib(?:\.[\w.]+)?$", source, re.M)
        body = re.sub(r"^(?:import [\w.]+|#print axioms [\w'.]+)[ \t]*$", "", source, flags=re.M)
        check(not re.search(r"^\s*(?:import |axiom |sorry\b|admit\b)", body, re.M), name)
        bodies.extend([f"\n-- {name}", "section", body, "end"])
    code = "\n".join([*dict.fromkeys(imports), *bodies, "",
                      *(f"#print axioms {n}" for n in audit), ""])
    return code.encode("utf-8"), audit


def build(lean, libs, stage, group, code, audit):
    path = Path("WardCheck") / (group + ".lean")
    (stage / path).parent.mkdir(parents=True, exist_ok=True)
    (stage / path).write_bytes(code)
    args = ["-j1", "--trust=0", "-DElab.async=false", "-o", str(path.with_suffix(".olean")), str(path)]
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])))
    print("sha256", digest(code), "lean", *args, flush=True)
    run = subprocess.run([lean, *args], cwd=stage, env=env, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(run.stdout, end="")
    print(group, "exit", run.returncode, flush=True)
    check(run.returncode == 0, "compilation failed")
    check("sorryAx" not in run.stdout and "declaration uses 'sorry'" not in run.stdout, group)
    rows = re.findall(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      run.stdout)
    check([n for n, _ in rows] == audit, f"missing or unexpected axiom reports in {group}")
    for n, values in rows:
        check({v.strip() for v in values.split(",") if v.strip()} <= STANDARD, n)
    print(group, "audited", len(audit), flush=True)


def kernel_replay(root, lean, libs, stage, groups, target):
    """Apply the repository's empty-kernel replay to all new theorem roots."""
    research = root / "n1/research"
    original = pinned(research / "gap_of_theory_20261227/Replay.lean",
                      "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9")
    driver = pinned(research / "lattice_gap_scalar_centering_20261230/ReplayDriver.lean.in",
                    "0d515b2031c31261ced9ce87b8680c66b88bb61583208c5225c0b824791c837f")
    # Retain the loader, axiom checks, origin checks and replay algorithm.
    prefix, _, _ = original.partition("def main (args : List String)")
    driver = driver.replace("`Joint", "`WardCheck." + target)
    driver = driver.replace("`ScalarCentering", "`WardCheck")
    roots = []
    for g in groups:
        for mod in OUR.get(g, "").split():
            code, _ = our_source(mod)
            ns = re.search(r"^namespace ([\w.]+)$", code, re.M)[1]
            roots.extend(ns + "." + n for n in re.findall(r"^(?:theorem|lemma) ([\w'.]+)", code, re.M))
    check(roots and len(roots) == len(set(roots)), "bad kernel root list")
    with tempfile.TemporaryDirectory(prefix="ward-kernel-") as tmp:
        wd = Path(tmp)
        (wd / "Check.lean").write_text(prefix + driver, encoding="utf-8")
        (wd / "modules.txt").write_bytes("".join(f"WardCheck.{g}\n" for g in groups).encode())
        (wd / "roots.txt").write_bytes("".join(f"{n}\n" for n in roots).encode())
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env["LEAN_NUM_THREADS"] = "1"
        print("empty kernel", len(roots), "theorems", flush=True)
        subprocess.run([lean, "-j1", "--run", "Check.lean", stage, lean.parent.parent / "lib/lean",
                        *libs], cwd=wd, env=env, check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=HERE.parents[2], help="base checkout for pinned inputs")
    p.add_argument("--target",
                   choices=["Core", "Weights", "Bridge", "Physical", "Canonical", "Relative"],
                   default="Relative")
    p.add_argument("--inputs-only", action="store_true", help="check sources without invoking Lean")
    p.add_argument("--kernel", action="store_true", help="also replay all new theorems from an empty kernel")
    args = p.parse_args()
    plan = json.loads((HERE / "sources.json").read_bytes())
    groups = set()

    def visit(g):
        if g not in groups:
            groups.add(g)
            for dep in IMPORTS[g]:
                visit(dep)

    visit(args.target)
    jobs = {g: bundle(g, plan, args.root) for g in IMPORTS if g in groups}
    print("source groups", *jobs, flush=True)
    if args.inputs_only:
        return
    lean, libs = environment()
    with tempfile.TemporaryDirectory(prefix="ward-") as d:
        for g, (source, audit) in jobs.items():
            build(lean, libs, Path(d), g, source, audit)
        if args.kernel:
            kernel_replay(args.root, lean, libs, Path(d), jobs, args.target)
    print("verified", args.target, sum(len(ns) for _, ns in jobs.values()), "axiom reports")


if __name__ == "__main__":
    main()
