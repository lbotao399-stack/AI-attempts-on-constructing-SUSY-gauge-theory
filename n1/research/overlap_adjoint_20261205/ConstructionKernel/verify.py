"""Build and kernel-replay the pinned finite SU(2) theorem. Python >= 3.9.

No project .olean files are used as input. Only a built Mathlib environment
matching the repository manifest is needed. See README.md for the command.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROJECT = HERE.parents[1] / "mass_gap_formal_20261227"
ENTRY = "Su2Construction.Exchange"
APART = ("Su2Construction.Definitions", "Su2Construction.Statement",
         "Su2Construction.Hits", "Su2Construction.CollarTerms", "Su2Construction.HaarStatement",
         "Su2Construction.Range", "Su2Construction.LocalStatement",
         "Su2Construction.CenterData", "Su2Construction.ProbeStatement", "Su2Construction.AxialStatement",
         "Su2Construction.TestData", "Su2Construction.TorusMove", "Su2Construction.TorusShift", "Su2Construction.TorusHaar", "Su2Construction.TorusMirror", "Su2Construction.TorusOperator", "Su2Construction.TorusReversal", "Su2Construction.AntiLift", "Su2Construction.MoveRow", "Su2Construction.MirrorRead", "Su2Construction.TimeData", "Su2Construction.WickData", "Su2Construction.DegreeData", "Su2Construction.InvariantData", "Su2Construction.SmearData", "Su2Construction.TestStatement", "Su2Construction.TimeStatement", "Su2Construction.ChartStatement", "Su2Construction.SmearStatement", "Su2Construction.TemporalStatement",
         "Su2Construction.DressData", "Su2Construction.DressMap", "Su2Construction.BoxData", "Su2Construction.BoxStatement", "Su2Construction.DressStatement", "Su2Construction.RadiusStatement", "Su2Construction.SpatialStatement",
         "Su2Thermal.Base",
         "Su2Thermal.Regulator",
         "Su2Thermal.Wilson",
         "Su2Thermal.Orientation",
         "Su2Thermal.Vacuum",
         "Su2Thermal.Sources",
         "Su2Thermal.Rotations",
         "Su2Thermal.TestData",
         "Su2Thermal.Moves",
         "Su2Thermal.Symmetry",
         "Su2Thermal.Transport",
         "Su2Thermal.Time",
         "Su2Thermal.Wick",
         "Su2Thermal.Invariant",
         "Su2Thermal.Smear",
         "Su2Thermal.Dress",
         "Su2Thermal.Cover",
         "Su2Thermal.Statement",
         "Su2Construction.ThermalStatement",
         "Su2Spatial.Cylinders",
         "Su2Spatial.Common",
         "Su2Spatial.Local",
         "Su2Spatial.FullSites",
         "Su2Spatial.Coordinates",
         "Su2Spatial.ThermalRows",
         "Su2Spatial.Iterated",
         "Su2Spatial.CellRow",
         "Su2Spatial.Completion",
         "Su2Spatial.Quasilocal",
         "Su2Spatial.Statement",
         "Su2Construction.ThermodynamicStatement",
         "Su2Mass.Data",
         "Su2Mass.Scale",
         "Su2Mass.Statement",
         "Su2Construction.EndpointStatement",
         "Su2Construction.Normalization",
         "Su2Construction.TestProducts",
         "Su2Block.Cells",
         "Su2Construction.WordLift",
         "Su2Construction.TestNorm",
         "Su2Construction.TestSeparation",
         "Su2Block.Free",
         "Su2Construction.TestIntegrable",
         "Su2Block.Separate",
         "Su2Block.Fiber",
         "Su2Block.Haar",
         "Su2Block.Borel",
         "Su2Block.Collapse",
         "Su2Block.Observable",
         "Su2Block.Tree",
         "Su2Block.Coisometry",
         "Su2Block.Internal",
         "Su2Block.Entries",
         "Su2Block.Mean",
         "Su2Block.GaugeTree",
         "Su2Block.Precision",
         "Su2Block.Centered",
         "Su2Block.Normal",
         "Su2Block.Mixed",
         "Su2Block.Operators",
         "Su2Block.Original",
         "Su2Block.Density",
         "Su2Block.Push",
         "Su2Block.Events",
         "Su2Block.Physical",
         "Su2Block.Statement",
         "Su2Construction.BlockingStatement",
         "Su2Iteration.Levels",
         "Su2Iteration.History",
         "Su2Iteration.Paths",
         "Su2Iteration.Left",
         "Su2Iteration.Variation",
         "Su2Iteration.Response",
         "Su2Iteration.Bilinear",
         "Su2Iteration.Microscopic",
         "Su2Iteration.Accumulate",
         "Su2Iteration.Entries",
         "Su2Iteration.Marks",
         "Su2Iteration.Images",
         "Su2Iteration.Mixed",
         "Su2Iteration.Regular",
         "Su2Iteration.WardBorel",
         "Su2Iteration.Conditional",
         "Su2Iteration.Divergence",
         "Su2Iteration.Remainder",
         "Su2Iteration.Transported",
         "Su2Iteration.Statement",
         "Su2Construction.IterationStatement",
         "Su2Construction.DressOperator",
         "Su2Joint.Factors",
         "Su2Joint.Atomic",
         "Su2Joint.Haar",
         "Su2Joint.Uniform",
         "Su2Joint.Noise",
         "Su2Joint.Contraction",
         "Su2Joint.Tags",
         "Su2Joint.SquareRoot",
         "Su2Joint.Conditional",
         "Su2Joint.Reference",
         "Su2Joint.RelativeKet",
         "Su2Joint.Borel",
         "Su2Joint.Image",
         "Su2Joint.Initial",
         "Su2Joint.Embedding",
         "Su2Joint.Extraction",
         "Su2Joint.TaggedFiber",
         "Su2Joint.Sources",
         "Su2Joint.SourceHit",
         "Su2Joint.SourceDensity",
         "Su2Joint.ReverseChain",
         "Su2Joint.Statement",
         "Su2Construction.JointStatement",
         "Su2Fine.Strip",
         "Su2Fine.TreeError",
         "Su2Fine.Energy",
         "Su2Fine.Neumann",
         "Su2Fine.Gradient",
         "Su2Fine.Cube",
         "Su2Fine.Lift",
         "Su2Fine.Comparison",
         "Su2Fine.JointAction",
         "Su2Fine.Statement",
         "Su2Construction.FineStatement",
         "Su2Weighted.Conjugate",
         "Su2Weighted.Slope",
         "Su2Weighted.Distance",
         "Su2Weighted.Cell",
         "Su2Weighted.Hamiltonian",
         "Su2Weighted.Cut",
         "Su2Weighted.Hilbert",
         "Su2Weighted.Dirac",
         "Su2Weighted.Trace",
         "Su2Weighted.Separate",
         "Su2Weighted.Links",
         "Su2Weighted.Route",
         "Su2Weighted.TreeChart",
         "Su2Weighted.Ball",
         "Su2Weighted.Support",
         "Su2Weighted.Marks",
         "Su2Weighted.Rotation",
         "Su2Weighted.AllOrders",
         "Su2Weighted.Flow",
         "Su2Weighted.MarkedCut",
         "Su2Weighted.Cycles",
         "Su2Weighted.Statement",
         "Su2Construction.WeightedStatement",
         "Su2Scalar.Segment",
         "Su2Scalar.Density",
         "Su2Scalar.Power",
         "Su2Scalar.Ratio",
         "Su2Scalar.Statement",
         "Su2Construction.ScalarStatement",
         "Su2Network.Distance",
         "Su2Network.Shell",
         "Su2Network.Walk",
         "Su2Network.Entry",
         "Su2Network.Rows",
         "Su2Network.Background",
         "Su2Network.Orientation",
         "Su2Network.Exponential",
         "Su2Network.Perturbation",
         "Su2Network.Hopping",
         "Su2Network.Wilson",
         "Su2Network.Slack",
         "Su2Network.Overlap",
         "Su2Network.Cell",
         "Su2Network.Tree",
         "Su2Network.Average",
         "Su2Network.Variation",
         "Su2Network.Radius",
         "Su2Network.Span",
         "Su2Network.Root",
         "Su2Network.Trace",
         "Su2Network.Collect",
         "Su2Network.Taylor",
         "Su2Network.Permutations",
         "Su2Network.Order",
         "Su2Network.Polynomial",
         "Su2Network.Fundamental",
         "Su2Network.Bracket",
         "Su2Network.Conjugation",
         "Su2Network.Statement",
         "Su2Construction.NetworkStatement",
         "Su2Construction.Tail",
         "Su2Construction.CenterLift",
         "Su2Block.Seam",
         "Su2Construction.CenterAction",
         "Su2Construction.CenterSupport",
         "Su2Construction.CenterSign",
         "Su2Construction.CenterPositive",
         "Su2Block.Spin",
         "Su2Joint.Energy",
         "Su2Fine.Adjoint",
         "Su2Fine.Chord",
         "Su2Fine.Support",
         "Su2Fine.Square",
         "Su2Fine.Wilson",
         "Su2Fine.Transfer",
         "Su2Schur.Ordered",
         "Su2Fine.Inverse",
         "Su2Schur.Auxiliary",
         "Su2Fine.Coercivity",
         "Su2Schur.Completing",
         "Su2Fine.Poincare",
         "Su2Fine.Pointwise",
         "Su2Weighted.Binomial",
         "Su2Weighted.Polar",
         "Su2Weighted.Lift",
         "Su2Weighted.WilsonChart",
         "Su2Weighted.AverageChart",
         "Su2Weighted.Chart",
         "Su2Weighted.Majorana",
         "Su2Schur.Scalar",
         "Su2Schur.Translation",
         "Su2Schur.Identity",
         "Su2Schur.Physical",
         "Su2Schur.Output",
         "Su2Network.Sparse",
         "Su2Schur.Spin",
         "Su2Schur.Complex",
         "Su2Schur.Resolvent",
         "Su2Schur.Route",
         "Su2Schur.Blocks",
         "Su2Schur.OpenSeries",
         "Su2Schur.Anchored",
         "Su2Schur.Endpoint",
         "Su2Schur.Transpose",
         "Su2Schur.Whole",
         "Su2Schur.Statement",
         "Su2Construction.SchurStatement",
         "Su2Joint.Reverse",
         "Su2Weighted.Inverse",
         "Su2Mass.VacuumProduct",
         "Su2Scalar.Reality",
         "Su2Scalar.Orientation",
         "Su2Scalar.Subtraction",
         "Su2Schur.Uniform",
         "Su2Quartic.Read",
         "Su2Quartic.Law",
         "Su2Quartic.Pairing",
         "Su2Quartic.Entries",
         "Su2Quartic.Exterior",
         "Su2Quartic.Partition",
         "Su2Quartic.Expectation",
         "Su2Quartic.Cumulant",
         "Su2Quartic.Covariance",
         "Su2Quartic.Decay",
         "Su2Quartic.PairBound",
         "Su2Quartic.Anchor",
         "Su2Quartic.Hybrid",
         "Su2Quartic.Difference",
         "Su2Quartic.Inverse",
         "Su2Quartic.SchurDifference",
         "Su2Quartic.Endpoints",
         "Su2Quartic.FiberChords",
         "Su2Quartic.HybridExtension",
         "Su2Quartic.Statement",
         "Su2Construction.QuarticStatement",
         "Su2Exchange.Connectivity",
         "Su2Exchange.Cancellation",
         "Su2Exchange.Criterion",
         "Su2Exchange.Branches",
         "Su2Exchange.GaugeLaw",
         "Su2Exchange.CellSlide",
         "Su2Exchange.Relate",
         "Su2Exchange.Changes",
         "Su2Exchange.Filling",
         "Su2Exchange.Rooted",
         "Su2Exchange.Coercive",
         "Su2Exchange.Peierls",
         "Su2Exchange.Surgery",
         "Su2Exchange.Guard",
         "Su2Exchange.FixedLinks",
         "Su2Exchange.ShellMass",
         "Su2Exchange.Transport",
         "Su2Exchange.Expansion",
         "Su2Exchange.FixedMean",
         "Su2Exchange.RowMass",
         "Su2Exchange.Quadratic",
         "Su2Exchange.Incidence",
         "Su2Exchange.Stiffness",
         "Su2Exchange.Taylor",
         "Su2Exchange.Combined",
         "Su2Exchange.AllFields",
         "Su2Exchange.Enlarged",
         "Su2Exchange.Choices",
         "Su2Exchange.ThermalLift",
         "Su2Exchange.GaugeCriterion",
         "Su2Exchange.Statement",
         "Su2Construction.ExchangeStatement")
LOCK = "9d49773fed739c3ca61474517a1f89b95a1ae91d69c5d16fc3dfe4f7eda2768d"
REPLAY = "c811bb9a3a3d563753804793d7e8bfb02c0879abc8c238885396060dbf68afce"
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
TARGET = "XuGap.Su2Construction.exchange_construction"
GOAL = "XuGap.Su2Construction.ExchangeConstruction"
PROHIBITED = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|opaque|native_decide|ofReduceBool|"
                        r"ofReduceNat|reduceBool|reduceNat|extern|implemented_by|initialize|debug|run_tac|"
                        r"run_cmd|run_meta|elab|macro|macro_rules|elab_rules)\b")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def checked(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"source mismatch: {path}")
    return data


def source_graph():
    sources = json.loads(checked(HERE / "sources.json", LOCK))
    graph, texts, todo = {}, {}, [ENTRY]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        record = sources[name]
        path = ROOT / record["path"]
        require(path.resolve().is_relative_to(ROOT), f"unbounded source path {name}")
        data = checked(path, record["sha256"])
        texts[name] = data
        # Only an additional hygiene check. The proof check is in Replay.lean.
        plain = re.sub(r"/-.*?-/|--[^\n]*", " ", data.decode(), flags=re.S)
        bad = PROHIBITED.search(plain)
        require(not bad, f"prohibited token {bad} in {name}")
        imports = re.findall(r"^import (\S+)", plain, re.M)
        graph[name] = [s for s in imports if s.split(".")[0] != "Mathlib"]
        todo.extend(graph[name])
    require(set(graph) == set(sources), "unreachable source in lock")
    require(set(APART).issubset(graph), "missing independent statement")
    tuple(TopologicalSorter(graph).static_order())
    checked(HERE / "Replay.lean", REPLAY)
    return texts, graph


def command(args, cwd, env=None):
    run = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(run.returncode == 0, f"failed {args[:5]}\n{run.stdout[-4000:]}")
    return run.stdout.strip()


def dependencies(directory, lean):
    manifest = json.loads(checked(directory / "lake-manifest.json", MANIFEST))
    checked(PROJECT / "lake-manifest.json", MANIFEST)
    libs = []
    for p in manifest["packages"]:
        pkg = directory / ".lake/packages" / p["name"]
        require(command(["git", "rev-parse", "HEAD"], pkg) == p["rev"], f"wrong dependency {pkg}")
        lib = (pkg / ".lake/build/lib/lean").resolve()
        if lib.is_dir():
            for top in ("Su2Construction", "XuGap", "SeaRows", "AffineLinks", "IndexFour", "IndexTransport", "LatticeLinks", "SplitIndex", "WilsonCompare", "Su2Thermal", "Su2Spatial", "Su2Mass", "Su2Block", "Su2Iteration", "Su2Joint", "Su2Fine", "Su2Weighted", "Su2Scalar", "Su2Network", "Su2Schur", "Su2Quartic", "Su2Exchange", "SeaRoots"):
                require(not (lib / top).exists() and not (lib / (top + ".olean")).exists(),
                        f"project objects in {lib}")
            libs.append(lib)
    require(any((p / "Mathlib.olean").is_file() for p in libs), "build Mathlib first")
    binary = Path(command([lean, "--print-prefix"], directory)) / "bin/lean"
    version = command([binary, "--version"], directory)
    require("version 4.19.0," in version, version)
    print(version, flush=True)
    return binary, libs


def clean_environment(paths):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    if paths:
        env.update(LEAN_PATH=os.pathsep.join(map(str, paths)))
    return env


def compile_one(name, data, directory, lean, paths):
    src = Path(*name.split(".")).with_suffix(".lean")
    (directory / src).parent.mkdir(parents=True, exist_ok=True)
    (directory / src).write_bytes(data)
    obj = src.with_suffix(".olean")
    out = command([lean, "-j1", "--trust=0", "-o", obj, src], directory, clean_environment(paths))
    require("declaration uses 'sorry'" not in out, name)
    if name == ENTRY:
        require(f"'{TARGET}' depends on axioms: [propext, Classical.choice, Quot.sound]" in out, out)
        print(out, flush=True)
    return (directory / obj).read_bytes() if name in APART else None


def compile_graph(lean, libs, stage, texts, graph, jobs):
    order = TopologicalSorter(graph)
    order.prepare()
    tasks, apart, count = {}, {}, 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                task = pool.submit(compile_one, name, texts[name], stage, lean, [stage, *libs])
                tasks[task] = name
            done, _ = concurrent.futures.wait(tasks, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in done:
                name = tasks.pop(task)
                data = task.result()
                if name in APART:
                    apart[name] = data
                order.done(name)
                count += 1
                if count % 30 == 0 or name.startswith(("Su2Exchange.", "Su2Quartic.", "Su2Schur.", "Su2Network.", "Su2Scalar.", "Su2Weighted.", "Su2Fine.", "Su2Joint.", "Su2Iteration.", "Su2Block.", "Su2Mass.", "Su2Spatial.", "Su2Construction.", "Su2Thermal.")):
                    print(f"[{count}/{len(graph)}] {name}", flush=True)
    return apart


def verify(directory, lean, jobs):
    texts, graph = source_graph()
    binary, libs = dependencies(directory, lean)
    # The upstream definitions are also recompiled. Only the pinned local statement
    # modules can supply local data to the proposition, checked by the replayer.
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        stage, apart = base / "stage", base / "apart"
        stage.mkdir()
        apart.mkdir()
        copies = compile_graph(binary, libs, stage, texts, graph, jobs)
        # Lean selects a whole namespace root from the first matching
        # search directory. Make the clean upstream objects available
        # there while leaving every independent object absent initially.
        for name in graph:
            if name in APART:
                continue
            obj = Path(*name.split(".")).with_suffix(".olean")
            (apart / obj).parent.mkdir(parents=True, exist_ok=True)
            (apart / obj).symlink_to(stage / obj)
        # A new statement can expose a transitive dependency of an older
        # statement. Use the whole graph, including the symlinked modules.
        for name in TopologicalSorter(graph).static_order():
            if name not in APART:
                continue
            second = compile_one(name, texts[name], apart, binary, [apart, *libs])
            require(second == copies[name], f"second compilation disagrees for {name}")
        print("Independent statement compilation agrees byte for byte.", flush=True)
        (base / "Replay.lean").write_bytes(checked(HERE / "Replay.lean", REPLAY))
        (base / "modules.txt").write_text("".join(n + "\n" for n in sorted(graph)))
        args = [binary, "-j1", "--run", "Replay.lean", stage, apart, "modules.txt",
                binary.parents[1] / "lib/lean", *libs]
        result = subprocess.run(args, cwd=base, env=clean_environment([]), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        require(result.returncode == 0 and f"the kernel accepts {TARGET} : {GOAL}" in result.stdout,
                "kernel replay incomplete")
    print(f"PASS {len(graph)} project modules, source lock {LOCK}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--env", type=Path, default=PROJECT, help="directory of the pinned Lake environment")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--sources-only", action="store_true", help="source hashes and graph, no proof verification")
    args = parser.parse_args()
    if args.sources_only:
        print(f"{len(source_graph()[0])} pinned project sources, no proof check")
    else:
        verify(args.env.resolve(), args.lean, args.jobs)
