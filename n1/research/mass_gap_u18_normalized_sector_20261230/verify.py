"""Pin the two original interfaces and replay the measured reductions from an empty kernel."""

import argparse
import shutil
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import runpy
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
TOOLS = runpy.run_path(str(HERE / "sources.py"))
V, C, ENTRY = [TOOLS[k] for k in ("V", "C", "ENTRY")]
path, reports = V["path"], V["reports"]
check, digest, dump, pinned = [C[k] for k in ("check", "digest", "dump", "pinned")]
HISTORICAL = [
    "GoT.gapOfTheory", "XuGap.MultipletChart.gap_from_continuum",
    "LatticeOpen.final_of_open", "LatticeOpen.final_of_massless",
    "LatticeOpen.final_of_open_weak", "LatticeOpen.final_of_massless_weak",
]


def compiler(packages):
    project = HERE.parent / "mass_gap_formal_20261227"
    lean = Path(sp.check_output(["elan", "which", "lean"], text=True).strip()).resolve()
    version = sp.check_output([lean, "--version"], text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94," in version, version)
    raw = pinned((project / "lake-manifest.json").read_bytes(),
                 "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
                 "Lake lockfile")
    root = (packages or project / ".lake/packages").resolve()
    libs = []
    for pkg in json.loads(raw)["packages"]:
        d = root / pkg["name"]
        rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=d, text=True).strip()
        check(rev == pkg["rev"], "wrong package revision " + pkg["name"])
        lib = (d / ".lake/build/lib/lean").resolve()
        if pkg["name"] != "Cli" or lib.is_dir():
            check(lib.is_dir(), "build package " + str(d))
            libs.append(lib)
    check(any((x / "Mathlib.olean").is_file() for x in libs), "missing Mathlib")
    print(version, "packages", len(json.loads(raw)["packages"]), flush=True)
    return lean, libs


def driver(raw, queries):
    """Retain the pinned GoT replay conditions and add these entry points and linkage tests."""
    code = raw.decode()
    names = sorted(sum(queries.values(), []))
    check(all(re.fullmatch(r"PhysicalSector\.[A-Za-z0-9_'.]+", n) for n in names), "bad name")
    extra = ",\n    ".join(chr(96) + n for n in names)
    checks = r'''  let some result := s.info[`PhysicalSector.reduction]? | refuse "no reduction"
  unless (result matches .thmInfo _) && result.levelParams.isEmpty &&
      result.type == mkConst `PhysicalSector.Claim do refuse "reduction type"
  let some a := s.info[`PhysicalSector.h1]? | refuse "missing H1 comparison"
  let some b := s.info[`XuGap.MultipletChart.gap_from_continuum]? | refuse "missing H1"
  unless (a matches .thmInfo _) && (b matches .thmInfo _) &&
      a.levelParams == b.levelParams && a.type == b.type do refuse "H1 type mismatch"
  unless s.origin[b.name]? == some `XuGap.ContinuumGap do refuse "H1 origin"
  let extra : List Name := [
    ROOTS]
  for n in extra do
    let some m := s.origin[n]? | refuse s!"missing {n}"
    unless m.getRoot == `PhysicalSector do refuse s!"wrong origin {m}"
  for m in verified.toList do
    unless s.modules.contains m do refuse s!"unreachable module {m}"
  let some compact := s.info[`PhysicalSector.canonical_h1]? | refuse "missing chart factorization"
  unless (compact matches .thmInfo _) && compact.levelParams == b.levelParams &&
      compact.type == b.type do refuse "canonical H1 type mismatch"
  let factor ← closure s.info [compact.name]
  for n in [`PhysicalSector.CanonicalData.spectrum, `XuGap.NativeSchwartz.gap_of_measured_circles,
            `PhysicalSector.h1_expansion, `PhysicalSector.Expansion.spectrum,
            `PhysicalSector.Expansion.canonical, `XuGap.WilsonIdentity.spatial,
            `XuGap.SurfaceRemainders.radial, `GlueLemma.circles_of_spacelike] do
    unless factor.contains n do refuse s!"H1 comparison bypasses {n}"
  let mut references := #[]
  for (ref, orig, reduced, old, new, origin) in [
      (`LatticeOpen.final_of_open, `PhysicalSector.original_open, `PhysicalSector.reduced_open,
       `LatticeOpen.OpenLeaves, `PhysicalSector.Residual, `LatticeOpen.Final),
      (`LatticeOpen.final_of_massless, `PhysicalSector.original_massless, `PhysicalSector.reduced_massless,
       `LatticeOpen.MasslessLeaves, `PhysicalSector.AtZero, `LatticeOpen.Massless),
      (`LatticeOpen.final_of_open_weak, `PhysicalSector.original_open_weak, `PhysicalSector.reduced_open_weak,
       `LatticeOpen.OpenLeaves, `PhysicalSector.Residual, `LatticeOpen.Weaker),
      (`LatticeOpen.final_of_massless_weak, `PhysicalSector.original_massless_weak, `PhysicalSector.reduced_massless_weak,
       `LatticeOpen.MasslessLeaves, `PhysicalSector.AtZero, `LatticeOpen.Weaker)] do
    let some r := s.info[ref]? | refuse s!"absent reference {ref}"
    let some q := s.info[orig]? | refuse s!"absent theorem {orig}"
    let some x := s.info[reduced]? | refuse s!"absent reduction {reduced}"
    unless s.origin[ref]? == some origin && (r matches .thmInfo _) &&
        (q matches .thmInfo _) && (x matches .thmInfo _) do refuse s!"wrong origin or kind {ref}"
    unless r.levelParams.isEmpty && q.levelParams.isEmpty && x.levelParams.isEmpty &&
        q.type == r.type do refuse s!"changed original type {ref}"
    let u := r.type.replace fun e => if e.isConstOf old then some (mkConst new) else none
    unless u == x.type && u != r.type do refuse s!"unexpected hypothesis change {reduced}"
    references := references.push ref
  for (k,N) in [(`PhysicalSector.Reduced.mk,22), (`PhysicalSector.AtZero.mk,2),
                (`PhysicalSector.Residual.mk,3), (`LatticeDag.Energy.FamilyEstimates.mk,8),
                (`LatticeOpen.WeakEstimates.mk,8), (`LatticeOpen.CommonLeaves.mk,24)] do
    let some (.ctorInfo c) := s.info[k]? | refuse s!"no constructor {k}"
    unless c.numFields == N do refuse s!"wrong field count {k}"
  let args (t : Expr) (count : Nat) : Array (Name × Expr × BinderInfo) := Id.run do
    let mut rest := t
    let mut fields := #[]
    for _ in [:count] do
      let .forallE n ty body bi := rest | return #[]
      fields := fields.push (n, ty, bi)
      rest := body.instantiate1 (mkFVar ⟨Name.str .anonymous s!"arg_{n}"⟩)
    return fields
  let some (.ctorInfo old) := s.info[`LatticeOpen.CommonLeaves.mk]? | refuse "original fields"
  let some (.ctorInfo new) := s.info[`PhysicalSector.Reduced.mk]? | refuse "new fields"
  let left := args old.type (old.numParams + old.numFields)
  let right := args new.type (new.numParams + new.numFields)
  unless old.numParams == 6 && new.numParams == 6 && left.size == 30 && right.size == 28 &&
      (left.filter fun p => p.1 != `fieldEquations && p.1 != `freeLimitLevel) == right &&
      (left.map Prod.fst).contains `fieldEquations && (left.map Prod.fst).contains `freeLimitLevel do
    refuse "the retained programme hypotheses changed"
  for (a,b,x,y) in [(`LatticeOpen.OpenLeaves.mk, `PhysicalSector.Residual.mk,
                      `LatticeOpen.OpenLeaves, `PhysicalSector.Residual),
                     (`LatticeOpen.MasslessLeaves.mk, `PhysicalSector.AtZero.mk,
                      `LatticeOpen.MasslessLeaves, `PhysicalSector.AtZero)] do
    let some (.ctorInfo ref) := s.info[a]? | refuse "original extended constructor"
    let some (.ctorInfo actual) := s.info[b]? | refuse "new extended constructor"
    let expect := ref.type.replace fun e =>
      if e.isConstOf x then some (mkConst y)
      else if e.isConstOf `LatticeOpen.CommonLeaves then some (mkConst `PhysicalSector.Reduced)
      else none
    unless expect == actual.type do refuse s!"changed extension {b}"
  let rank ← closure s.info [`PhysicalSector.free_rank_all]
  for n in [`PhysicalSector.rawLabel_injective, `PhysicalSector.lengths_zero,
            `PhysicalSector.first_symbol, `PhysicalSector.leading_jet, `PhysicalSector.split_factor,
            `PhysicalSector.symbol_null, `PhysicalSector.free_super_values,
            `PhysicalSector.central_substitution, `PhysicalSector.sample_curvature,
            `PhysicalSector.sample_gluino, `PhysicalSector.radial_primitive,
            `PhysicalSector.dirac_left, `PhysicalSector.dirac_right, `PhysicalSector.invariant_lift,
            `PhysicalSector.adjoint_det, `PhysicalSector.average_block, `PhysicalSector.kind_monomial,
            `LatticeGap.freeNull, `LatticeGap.Smooth.Free, `LatticeDag.RingSplit.FreeModel.Low] do
    unless rank.contains n do refuse s!"free rank bypasses {n}"
  for n in [`LatticeDag.RingSplit.ShortDistanceFrame, `LatticeDag.FieldNodes.SectorFreeLimit,
            `LatticeDag.FieldNodes.FieldEquations, `LatticeDag.FieldNodes.FreeLimitLevel,
            `GoT.gapOfTheory] do
    if rank.contains n then refuse s!"free rank uses physical input {n}"
  let direct ← closure s.info [`PhysicalSector.reduced_massless]
  for n in [`PhysicalSector.mixed_nullity, `PhysicalSector.kernel_of_sector,
            `PhysicalSector.dimensions, `PhysicalSector.field_equations, `PhysicalSector.free_rank_all,
            `LatticeOpen.square_of_frame, `Recon.squareNotClosed, `PhysicalSector.massless_lattice, `PhysicalSector.direct,
            `PhysicalSector.compact_detects, `PhysicalSector.compact_all, `PhysicalSector.compact_data,
            `PhysicalSector.compact_circles, `PhysicalSector.compact_product,
            `PhysicalSector.compact_sheet, `PhysicalSector.compact_spacelike, `PhysicalSector.compact_radial,
            `PhysicalSector.Expansion.canonical, `PhysicalSector.Expansion.spectrum,
            `GlueLemma.circles_of_spacelike, `PhysicalSector.sector_input, `PhysicalSector.normalized,
            `PhysicalSector.same_probe, `PhysicalSector.field_dagger, `PhysicalSector.exhausts,
            `PhysicalSector.CanonicalData.spectrum, `XuGap.NativeSchwartz.gap_of_measured_circles,
            `PhysicalSector.odd_local, `PhysicalSector.extreme, `PhysicalSector.agreement,
            `PhysicalSector.application_at, `PhysicalSector.from_family, `PhysicalSector.on_lattices,
            `LatticeOpen.Massless.massComparison, `LatticeOpen.Massless.contact,
            `LatticeDag.FieldNodes.SectorFreeLimit, `Recon.orderedKernel, `WardReal.wardAtRealTime] do
    unless direct.contains n do refuse s!"direct branch bypasses {n}"
  for n in [`GoT.gapOfTheory, `LatticeGap.final_of_existence, `PhysicalSector.charge,
            `PhysicalSector.native, `XuGap.NativeSchwartz.weak_ordinary, `XuGap.AmbientNet,
            `PhysicalSector.canonical_h1, `XuGap.MultipletChart.gap_from_continuum,
            `LatticeDag.FieldNodes.freeLimit_of_level, `LatticeDag.FieldNodes.nullFields_of_leaves,
            `LatticeOpen.CommonLeaves.fieldEquations, `LatticeOpen.CommonLeaves.freeLimitLevel,
            `LatticeDag.FieldNodes.FreeLimitLevel] ++ references.toList do
    if direct.contains n then refuse s!"unexpected route through {n}"
  let analytic ← closure s.info [result.name]
  for n in [`PhysicalSector.direct, `PhysicalSector.magnetic_positive,
            `PhysicalSector.faithful, `PhysicalSector.SourceRank.smeared,
            `PhysicalSector.signed, `PhysicalSector.running, `XuGap.Filled.cell_numerator] do
    unless analytic.contains n do refuse s!"interaction branch bypasses {n}"
  for (n,ty,link) in [(`PhysicalSector.real_reduction, `PhysicalSector.RealClaim, `PhysicalSector.real_choice),
                      (`PhysicalSector.sample_reduction, `PhysicalSector.SampleClaim, `PhysicalSector.samples_compact)] do
    let some r := s.info[n]? | refuse s!"missing {n}"
    unless (r matches .thmInfo _) && r.levelParams.isEmpty && r.type == mkConst ty do refuse s!"wrong type {n}"
    let branch ← closure s.info [n]
    for k in [link, `PhysicalSector.marked_bounds, `PhysicalSector.marked_pair,
              `PhysicalSector.direct, `PhysicalSector.signed] do
      unless branch.contains k do refuse s!"{n} bypasses {k}"
  let some g := s.info[`PhysicalSector.grid_reduction]? | refuse "missing grid theorem"
  unless (g matches .thmInfo _) && g.levelParams.isEmpty && g.type == mkConst `PhysicalSector.GridClaim do
    refuse "wrong grid conclusion"
  let grid ← closure s.info [g.name]
  for n in [`PhysicalSector.grid_selected, `PhysicalSector.real_choice, `PhysicalSector.common_colour,
            `PhysicalSector.GridWindows.readings, `PhysicalSector.Grids.derivative, `PhysicalSector.Grids.pair,
            `PhysicalSector.grid_ratio, `PhysicalSector.cleared_pair, `PhysicalSector.pair_expansion,
            `PhysicalSector.magnetic_independent, `PhysicalSector.large_independent, `PhysicalSector.cleared_scale,
            `PhysicalSector.inserted_derivatives, `PhysicalSector.magnetic_positive,
            `PhysicalSector.direct, `PhysicalSector.signed] do
    unless grid.contains n do refuse s!"grid branch bypasses {n}"
  for n in [`PhysicalSector.Marked, `PhysicalSector.SmallMatch, `PhysicalSector.SampleSupply] do
    if grid.contains n then refuse s!"grid branch still needs {n}"
  let best ← closure s.info [`PhysicalSector.PureGap.optimal]
  unless best.contains `GoT.Physical.weyl do refuse "missing optimal threshold proof"
  let comparison ← closure s.info [a.name]
  for n in [`PhysicalSector.measured_gap, `PhysicalSector.measurements] do
    unless comparison.contains n do refuse s!"comparison bypasses {n}"
  let all ← closure s.info (theoremName :: b.name :: references.toList ++ literals ++ extra)'''.replace("ROOTS", extra)
    edits = [
        ("def entry := " + chr(96) + "GapOfTheory", "def entry := " + chr(96) + ENTRY),
        ("  let all ← closure s.info (theoremName :: literals)", checks),
        ("  return 0\n",
         '  IO.println s!"PASS PhysicalSector.reduction : PhysicalSector.Claim, H1 type, '
         'four original signatures, 22 retained common fields, all-weight rank, direct normalized spectrum, {extra.length} local roots"\n  return 0\n'),
    ]
    for old, new in edits:
        check(code.count(old) == 1, "unexpected replay file " + old)
        code = code.replace(old, new)
    return code.encode()


def environment(dirs):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, dirs)), LEAN_NUM_THREADS="1",
               LEAN_ABORT_ON_PANIC="1")
    return env


def kernel(stage, lean, libs, texts, program, queries):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        apart = work / "statement"
        for name in ("GoT.Defs", "GoT.Stmt.Root"):
            src = path(name)
            obj = src.with_suffix(".olean")
            (apart / src).parent.mkdir(parents=True, exist_ok=True)
            (apart / src).write_bytes(texts[name])
            sp.run([lean, "-j1", "--trust=0", "-o", obj, src], cwd=apart,
                   env=environment([apart, *libs]), timeout=3600, check=True)
            check((apart / obj).read_bytes() == (stage / obj).read_bytes(), "statement " + name)
        print("PASS separate GoT statement objects", flush=True)
        (work / "modules.txt").write_text("".join(n + "\n" for n in sorted(texts)))
        (work / "Replay.lean").write_bytes(program)
        cmd = [lean, "-s65536", "--run", "Replay.lean", stage, apart, "modules.txt",
               lean.parents[1] / "lib/lean", *libs]
        out = []
        with sp.Popen(cmd, cwd=work, env=environment([]), stdout=sp.PIPE,
                      stderr=sp.STDOUT, text=True) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                out.append(line)
            code = proc.wait()
        result = "".join(out)
        check(code == 0 and "the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root" in result
              and "PASS PhysicalSector.reduction : PhysicalSector.Claim, H1 type, "
              f"four original signatures, 22 retained common fields, all-weight rank, direct normalized spectrum, {sum(map(len, queries.values()))} local roots" in result,
              "empty kernel replay")


def compile_module(stage, lean, libs, name, queries=None):
    src, obj = path(name), path(name, ".olean")
    flags = ["-j1", "--trust=0"]
    if queries:
        flags += ["-s65536", "-DElab.async=false", "-DwarningAsError=true"]
    proc = sp.run([lean, *flags, "-o", obj, src], cwd=stage, env=environment([stage, *libs]),
                  timeout=21600, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    out = proc.stdout
    (stage / "reports" / (name + ".log")).write_text(out)
    check(proc.returncode == 0 and (stage / obj).is_file() and
          not any(s in out for s in ("declaration uses 'sorry'", "sorryAx", "PANIC", "error:")),
          f"{name} exit {proc.returncode}\n{out[-2600:]}")
    return reports(name, out, queries) if queries else {}


def build(stage, lean, libs, meta, inherited, jobs):
    graph = meta["graph"]
    check(all(set(graph[n]) <= inherited for n in inherited), "incomplete import closure")
    order = TopologicalSorter({n: set(req) - inherited for n, req in graph.items()
                               if n not in inherited})
    order.prepare()
    readings, todo = {}, {}
    count = len(inherited)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                q = meta["queries"].get(name)
                todo[pool.submit(compile_module, stage, lean, libs, name, q)] = name
            for job in wait(todo, return_when=FIRST_COMPLETED).done:
                name = todo.pop(job)
                try:
                    result = job.result()
                except BaseException:
                    for other in todo:
                        other.cancel()
                    raise
                check(not readings.keys() & result.keys(), "duplicate report")
                readings.update(result)
                order.done(name)
                count += 1
                print(count, name, len(result), flush=True)
    check(count == len(graph) and set(readings) == set(sum(meta["queries"].values(), [])),
          "missing build results")
    print(f"PASS {count - len(inherited)} compiled here, {len(readings)} reports", flush=True)
    (stage / "readings.json").write_bytes(dump(readings))
    roots = [*HISTORICAL, *sorted(readings)]
    (stage / "Joint.lean").write_text(
        f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in roots))
    joint = compile_module(stage, lean, libs, "Joint", roots)
    check(readings == {k: v for k, v in joint.items() if k not in HISTORICAL},
          "joint historical report mismatch")
    (stage / "joint.json").write_bytes(dump(joint))
    print(f"PASS joint reports {len(joint)} including GoT, H1 and LatticeOpen, {digest(dump(joint))}",
          flush=True)


def shared_inputs(source, root, texts, meta, base):
    """Link only upstream modules with identical full transitive source closures.

    Use a completed local stage. Keep it immutable during verification. Every
    client is elaborated afresh, and the empty-kernel replay is unchanged.
    """
    other = json.loads((source / "manifest.json").read_bytes())
    inherited = set()
    for n in TopologicalSorter(meta["graph"]).static_order():
        deps = meta["graph"][n]
        if n not in base or not set(deps) <= inherited or other["graph"].get(n) != deps:
            continue
        src, obj = source / path(n), source / path(n, ".olean")
        if (other["sources"][n][-1] != digest(texts[n]) or not src.is_file()
                or src.read_bytes() != texts[n] or not obj.is_file() or not obj.stat().st_size):
            continue
        dest = root / path(n, ".olean")
        try:
            os.link(obj, dest)
        except OSError:
            shutil.copyfile(obj, dest)
        inherited.add(n)
    print("Shared transitive inputs", len(inherited), digest(dump(sorted(inherited))), flush=True)
    return inherited


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--out", type=Path, help="new directory for build and reports")
    p.add_argument("--packages", type=Path, help="Lake package directory for the pinned lockfile")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="check sources and driver only")
    mode.add_argument("--replay-only", type=Path, help="check sources and replay supplied objects")
    mode.add_argument("--input-objects", type=Path, help="reuse just the upstream objects")
    mode.add_argument("--shared-inputs", type=Path, help="reuse matching upstream closures from a prior stage")
    a = p.parse_args()
    check(a.jobs > 0 and not ((a.sources_only or a.replay_only) and a.out), "invalid options")
    texts, meta, raw = TOOLS["dependencies"]()
    base = set(texts)
    queries = TOOLS["client"](texts, meta)
    program = driver(raw, queries)
    print("Replay driver", digest(program), flush=True)
    if a.sources_only:
        return
    lean, libs = compiler(a.packages)
    if a.replay_only:
        root = a.replay_only.resolve()
        for n in texts:
            check((root / path(n)).read_bytes() == texts[n], "source mismatch " + n)
            obj = root / path(n, ".olean")
            check(obj.is_file() and obj.stat().st_size, "object missing " + n)
        kernel(root, lean, libs, texts, program, queries)
        return
    with tempfile.TemporaryDirectory() as tmp:
        root = a.out.resolve() if a.out else Path(tmp) / "build"
        V["stage_sources"](root, texts, libs)
        (root / "manifest.json").write_bytes(dump(meta))
        if a.input_objects:
            V["import_objects"](root, texts, a.input_objects.resolve(), base)
        inherited = base if a.input_objects else set()
        if a.shared_inputs:
            inherited = shared_inputs(a.shared_inputs.resolve(), root, texts, meta, base)
        build(root, lean, libs, meta, inherited, a.jobs)
        kernel(root, lean, libs, texts, program, queries)


if __name__ == "__main__":
    main()
