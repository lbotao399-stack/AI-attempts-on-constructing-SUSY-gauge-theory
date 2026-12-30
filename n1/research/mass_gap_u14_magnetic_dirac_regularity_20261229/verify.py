"""Rebuild regularity of the selected magnetic Dirac kernel and its pinned imports."""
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
OVERLAP = HERE.parent / "overlap_adjoint_20261205"
BASE = "a002e87657453c850337ec0c5d6a2112a4485110"
HISTORICAL = "b861ff272878c7f5121363e73bce8288b78eccd2"
PARENTS = {"CellKernel", "FieldDensity", "XuGap.ActualStationaryNativeRosterCtorRead948",
           "XuGap.ActualStationaryTwoPhaseNativeBand948", "XuGap.ActualStationaryHistoryRealBand948"}
ENTRY = "Regularity.Conclusion"
LOCAL = {"Absorption", "Adjoints", "Annulus", "BetaEuler",
         "BoundaryBound", "Bump", "CapAccuracy", "CapBox",
         "CapClock", "CapGrid", "CapSlope", "Carleman",
         "CellBound", "CenterScale", "ChartData", "Chord",
         "ClassicalSpace", "Clifford", "ClosedGraph", "Complement",
         "Conclusion", "Connection", "Continuation", "Contraction",
         "CoreRange", "Cover", "CoverIntegral", "Deck",
         "Descent", "Diagonal", "Differential", "DiracTest",
         "Distribution", "Eliminate", "EulerAlgebra", "FineResponse",
         "FixedProfile", "ForceBound", "Fredholm", "Frequency",
         "GainBound", "Geometry", "Glue", "Green",
         "GreenOperator", "HistoryBand", "HistoryCaps", "HistoryIdentity",
         "HistoryJets", "HistoryLabels", "HistoryLimit", "HistoryRead",
         "HistoryRoster", "Identification", "ImageNorm", "Inset",
         "Inside", "Joint", "JointConnection", "Lift",
         "LocalDensity", "LocalProfile", "LocalRead", "LogRadius",
         "Lower", "LowerIntegral", "LowerOrder", "Mean",
         "Measurement", "Modes", "Moment", "MonotonePair",
         "NoBlind", "Observability", "Operator", "Ordered",
         "PairBound", "Partner", "PatchOrder", "PeriodCell",
         "PeriodicCap", "PhysicalBox", "PhysicalBumps", "PhysicalChain",
         "PhysicalDelay", "PhysicalDepth", "PhysicalFloor", "PhysicalOrder",
         "PhysicalPair", "PhysicalPartner", "PhysicalPeriod", "PhysicalSupport",
         "PhysicalVolume", "PolarAdjoint", "PoleRead", "PositiveFamily",
         "Price", "Probe", "Profiles", "Projection",
         "Propagate", "Puncture", "RadialAction", "RadialRegion",
         "RadialWeight", "Radius", "RampSlope", "RapidSeries",
         "ReducedInverse", "Residue", "Resolution", "Resolvent",
         "ScalarGain", "ScaleGain", "ScaleInside", "ScaleWeight",
         "Separate", "Separated", "SharedClock", "SmoothFiber",
         "SmoothMatrix", "SpaceIso", "SpinRadius", "TerminalCaps",
         "Theta", "Torus", "Trial", "TrialClifford",
         "TrialLeibniz", "TrialMaps", "TwoScales", "UniformField",
         "UniformProfile", "WeakAction", "WeakSpace", "WeightedMass",
         "WeightedTerms", "Width", "Window", "WindowSlope"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=21600)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def sources(dest, donors_only):
    tree = {}
    for row in run(ROOT, "git", "ls-tree", "-r", BASE, "--", "lean", "n1/research").splitlines():
        meta, name = row.split("\t", 1)
        tree[ROOT / name] = meta.split()[2]
    # Reproduce OperatorTransfer's historical 19-import aggregate.
    tree[PROJECT / "XuGap.lean"] = run(ROOT, "git", "rev-parse",
        HISTORICAL + ":" + str((PROJECT / "XuGap.lean").relative_to(ROOT)))

    def pinned(path):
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
    paths, hashes = {}, {}
    for folder in ("MagneticGrid", "NativeGrid", "MagneticSource", "MagneticTest", "MagneticFine",
                   "MagneticSector", "MagneticLimit"):
        spec = json.loads(pinned(OVERLAP / folder / "PINNED_AUDIT.json"))
        for name, item in spec["modules"].items():
            src = item["source"]
            path = (ROOT if "/" in src else OVERLAP / folder) / src
            check(paths.setdefault(name, path) == path, name)
            check(hashes.setdefault(name, item["sha256"]) == item["sha256"], name)

    # Countable native families, the two-stage Taylor jets and their original
    # stationary Band. Resolve only from the three named trees at BASE.
    for folder in ("mass_gap_u03_actual_curved_stationary_countable_roster_20261229",
                   "mass_gap_u03_actual_native_rows_sampled_band_dec29",
                   "mass_gap_u03_actual_stationary_primary_hessian_20261229"):
        for path in tree:
            if (path.parent == HERE.parent / folder and path.suffix == ".lean" and
                    path.stem.startswith(("ActualStationary", "NativeStationary"))):
                key = "XuGap." + path.stem
                check(paths.setdefault(key, path) == path, key)

    def source(name):
        f = Path(*name.split(".")).with_suffix(".lean")
        if name in paths:
            return paths[name]
        if name in {"ChiralRootDescent", "MassGapBootstrap"}:
            return ROOT / "lean" / f
        if name.startswith("LocalBounds."):
            return PROJECT / f if PROJECT / f in tree else PROJECT / "PhysicalFields" / f
        if name == "XuGap" or name.startswith("XuGap."):
            return PROJECT / f
        return OVERLAP / "OperatorTransfer" / f

    if not donors_only:
        check({p.stem for p in HERE.glob("*.lean")} == LOCAL, "unexpected local module")
    graph, names, external, catalog = {}, {}, {}, {}
    queue = list(PARENTS) if donors_only else [ENTRY]
    while queue:
        name = queue.pop()
        if name in graph:
            continue
        own = name.startswith("Regularity.")
        if own:
            check(name.split(".")[1] in LOCAL, name)
            data = (HERE / (name.split(".")[1] + ".lean")).read_bytes()
        else:
            path = source(name)
            data = pinned(path)
            sha = hashlib.sha256(data).hexdigest()
            check(hashes.get(name, sha) == sha, name)
            catalog[name] = [str(path.relative_to(ROOT)), sha]
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", data.decode(), flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque|"
                            r"elab|extern|run_cmd)\b", plain), f"unexpected trust in {name}")
        imports = re.findall(r"(?m)^import\s+([\w.]+)", plain)
        external[name] = {k for k in imports if k.partition(".")[0] == "Mathlib"}
        graph[name] = [k for k in imports if k not in external[name]]
        queue.extend(graph[name])
        audits = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", plain)
        check((audits or name == "XuGap") and len(audits) == len(set(audits)), name)
        names[name] = audits
        if own:
            decl = re.findall(r"(?m)^(?:def|theorem|lemma|abbrev|structure) ([\w'.]+)", plain)
            check({"XuGap.MagneticGrid.Regularity." + k for k in decl} == set(audits),
                  f"unaudited public declaration in {name}")
        target = dest.joinpath(*name.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    check(PARENTS <= set(graph) and len(catalog) == 1693, "missing original modules")
    if not donors_only:
        check(all("Regularity." + n in graph for n in LOCAL), "unreachable local module")
    encoded = (json.dumps(catalog, sort_keys=True, indent=2) + "\n").encode()
    signature = hashlib.sha256(encoded).hexdigest()
    print(f"Donor catalog: {len(catalog)} modules, sha256 {signature}", flush=True)
    check(signature == "34003defd7ab5ebdef2443f0e1fe7687ad1fa7b4148679f3b96dd614da811d22", "donor closure changed")
    list(TopologicalSorter(graph).static_order())
    (dest / "donors.json").write_bytes(encoded)
    (dest / "mathlib.txt").write_text("\n".join(sorted(set.union(*external.values()))) + "\n")
    return graph, names, external


def focus(dest, graph, external):
    """Replace aggregate imports and specialize two proofs in the staging tree.
    Supplement directly dependent modules where they previously used reexports.
    Check the original donor manifest before entering this function.
    """
    plan = json.loads((HERE / "imports.json").read_text())
    check(set(plan) == {"common", "add"}, "unexpected import plan")
    common, additional = plan["common"], plan["add"]
    check(isinstance(additional, dict), "expected an import map")
    broad = {n for n in graph if "Mathlib" in external[n]}
    check(len(broad) == 35, sorted(broad))
    affected = set()
    for n in TopologicalSorter(graph).static_order():
        if n in broad or any(d in affected for d in graph[n]):
            affected.add(n)
    donors = {n for n in affected if not n.startswith("Regularity.")}
    check(set(additional) <= donors, "supplement outside umbrella dependents")
    check(len(donors) == 753, len(donors))

    def imports(modules):
        check(isinstance(modules, list) and modules and modules == sorted(set(modules)), modules)
        for name in modules:
            check(re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)+", name), name)
        return "".join("import " + m + "\n" for m in modules)

    def non_imports(s):
        return re.sub(r"(?m)^import Mathlib(?:\.[A-Za-z0-9_]+)*\n", "", s)

    changes = {}
    comparator = "XuGap.ActualNativePhysicalSignComparator"
    check(comparator in donors and "EightRead" in additional, "missing scoped donor")
    for name in sorted(broad | additional.keys() | {comparator, "WilsonLift", "WilsonAction"}):
        path = dest.joinpath(*name.split(".")).with_suffix(".lean")
        original = path.read_bytes()
        text = original.decode()
        if name in broad:
            check(text.count("import Mathlib\n") == 1, name)
            text = text.replace("import Mathlib\n", imports(common))
            external[name].remove("Mathlib")
            external[name].update(common)
        if name in additional:
            text = imports(additional[name]) + text
            external[name].update(additional[name])
        check(non_imports(original.decode()) == non_imports(text), f"non-import change in {name}")
        if name == "EightRead":
            # The nested dual and two submodule instances found under this
            # import list exceed the default size limit for instance search.
            step = "theorem eight_small (a : 32 ≤ n) (k : ℕ) :"
            check(text.count(step) == 1, "unexpected eight-dimensional bound")
            text = text.replace(step, "set_option synthInstance.maxSize 8192 in\n" + step)
        if name == "WilsonLift":
            # Resolving finite dimensionality for the continuous spin
            # endomorphisms needs a larger instance tree in this scope.
            step = "def linkMap (A : Config n) (z : Index) : SpinMap →L[ℂ] LinkEnd n :="
            check(text.count(step) == 1, "unexpected spin link map")
            text = text.replace(step, "set_option synthInstance.maxSize 8192 in\n" + step)
        if name == "WilsonAction":
            # Compare link values explicitly, avoiding a large reduction
            # in the kernel. Keep the exact type of mean_action.
            step = ("  ((ContinuousLinearMap.apply ℂ (LinkFields n) (readField n v)).hasSum\n"
                    "    (physical_series A)).tsum_eq.symm")
            check(text.count(step) == 1, "unexpected mean action")
            proof = """  by
  have q := ((ContinuousLinearMap.apply ℂ (LinkFields n) (readField n v)).hasSum
    (physical_series A)).tsum_eq.symm
  have e (z : Index) : linkMap A z (KOp 0 z) (readField n v) = meanOffset 0 A v z := by
    apply PiLp.ext
    intro x
    rw [link_eval,mean_value]
  exact q.trans (tsum_congr e)"""
            text = text.replace(step, proof)
        if name == comparator:
            # In the smaller import context, generic instance search for
            # IsScalarTower ℂ COp COp fails. The same equality of composed
            # continuous linear maps holds definitionally at this type.
            # This is a tactic inside a proof, with exactly the original type.
            step = "        rw [smul_mul_assoc]\n"
            check(text.count(step) == 1 and original.decode().splitlines()[64] == step.rstrip(),
                  "unexpected comparator proof")
            text = text.replace(step, "        rfl\n")
        data = text.encode()
        path.write_bytes(data)
        changes[name] = [hashlib.sha256(b).hexdigest() for b in (original, data)]
    imports_used = sorted(set.union(*external.values()))
    check("Mathlib" not in imports_used, "aggregate remained")
    encoded = (json.dumps(changes, sort_keys=True, indent=2) + "\n").encode()
    (dest / "focused.json").write_bytes(encoded)
    (dest / "mathlib.txt").write_text("\n".join(imports_used) + "\n")
    print(f"Focused staging: {len(broad)} aggregate imports, {len(changes)} staged changes including two proof terms, "
          f"{len(donors)} donor dependents including the importers, "
          f"sha256 {hashlib.sha256(encoded).hexdigest()}", flush=True)


def environment(dest, graph):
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
    return dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *libs]), LEAN_NUM_THREADS="1")


def build(dest, env, name, expected):
    path = Path(*name.split(".")).with_suffix(".lean")
    out = run(dest, "lean", "-j1", "--trust=0", "-o", path.with_suffix(".olean"), path, env=env)
    audit_reports(dest, env, name, expected, out)


def audit_reports(dest, env, name, expected, out):
    if name == "LocalBounds.Small":
        # The original Lean module checks 72 reports inside #guard_msgs.
        # Ask for those names again after import so the machine audit
        # also sees all the messages independently of the guards.
        source = (dest / "LocalBounds" / "Small.lean").read_text()
        guarded = re.findall(r"(?m)^#guard_msgs in\n#print axioms (XuGap\.[\w.']+)$", source)
        check(len(guarded) == len(set(guarded)) == 72, "unexpected guarded checks")
        query = "import LocalBounds.Small\n" + "".join(f"#print axioms {n}\n" for n in guarded)
        (dest / "SmallCheck.lean").write_text(query)
        addendum = run(dest, "lean", "-j1", "--trust=0", "SmallCheck.lean", env=env)
        out = out + "\n" + addendum
    (dest / "reports" / (name + ".log")).write_text(out + "\n")
    seen = set()
    for line in re.sub(r"\n[ \t]+", " ", out).splitlines():
        if name == "XuGap.ActualU2GWAlgebra" and line == "Try this: abel_nf":
            continue
        match = REPORT.fullmatch(line)
        check(match, f"unexpected diagnostic {name}: {line}")
        k, used = match.groups()
        check(not used or set(used.split(", ")) <= AXIOMS, line)
        check(k not in seen, f"duplicate report {k}")
        seen.add(k)
    check(len(seen) == len(expected), f"{name}: expected {len(expected)} reports, got {len(seen)}")
    for k in sorted(expected, key=len, reverse=True):
        actual = [a for a in seen if a == k or a.endswith("." + k)]
        check(len(actual) == 1, f"{name}: unresolved report {k} in {seen}")
        seen.remove(actual[0])


def public_check(dest, env, names):
    public = sorted(k for n in LOCAL for k in names["Regularity." + n])
    check(len(set(public)) == len(public), "duplicate local declaration")
    (dest / "PublicCheck.lean").write_text("import " + ENTRY + "\n" + "".join(
        f"#print axioms {k}\n" for k in public))
    build(dest, env, "PublicCheck", public)
    print(f"PASS {len(public)} public declarations rechecked from one import", flush=True)


def replay(dest, graph, names, jobs, donors_only):
    env = environment(dest, graph)
    (dest / "reports").mkdir()
    g = TopologicalSorter(graph)
    g.prepare()
    tasks = {}
    done = 0
    with ThreadPoolExecutor(jobs) as pool:
        while g.is_active():
            for name in g.get_ready():
                tasks[pool.submit(build, dest, env, name, names[name])] = name
            for task in wait(tasks, return_when=FIRST_COMPLETED).done:
                task.result()
                m = tasks.pop(task)
                g.done(m)
                done += 1
                if done % 20 == 0 or m.startswith("Regularity."):
                    print(done, m, flush=True)
    print(f"PASS {done} modules, {sum(map(len,names.values()))} reports", flush=True)
    if not donors_only:
        public_check(dest, env, names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--focused", action="store_true",
                        help="use the explicit Mathlib imports in imports.json only in the staged tree")
    parser.add_argument("--donors-only", action="store_true")
    parser.add_argument("--out", type=Path, help="new directory for staged Lean sources and reports")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    check(args.jobs > 0, "jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="dirac-kernel-") as tmp:
        dest = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            dest.mkdir()
        graph, names, external = sources(dest, args.donors_only)
        if args.focused:
            focus(dest, graph, external)
        print(f"Sources OK: {len(graph)} modules, {sum(map(len,names.values()))} reports",
              flush=True)
        if not args.sources_only:
            replay(dest, graph, names, args.jobs, args.donors_only)


if __name__ == "__main__":
    main()
