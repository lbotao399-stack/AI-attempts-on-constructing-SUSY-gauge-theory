"""Build ordered bounds and reflection at the original residual mass. See replay.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CAT = runpy.run_path(str(HERE / "inputs.py"))
check, digest, dump = (CAT[k] for k in ("check", "digest", "dump"))
ENTRY = "MassBridge.Result"
FOLDERS = {"MassBridge": HERE}
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
REPORT = re.compile(r"'([a-zA-Z0-9_'.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
DECL = re.compile(r"^(?:theorem|lemma|abbrev|def|inductive|structure) ([^\s]+)", re.M)
BANNED = re.compile(
    r"\b(axiom|sorry|sorryAx|admit|unsafe|partial|opaque|native_decide|extern|implemented_by|"
    r"by_elab|elab|macro|syntax|run_meta|run_cmd|run_tac|initialize|ofReduceBool|ofReduceNat|"
    r"reduceNat|reduceBool|prelude|csimp|builtin_\w+)\b|#(?!print axioms )\w+"
)


def path(name, ext=".lean"):
    return Path(*name.split(".")).with_suffix(ext)


def local(texts, meta):
    queries = {}
    files = [(ns, file) for ns, folder in FOLDERS.items() for file in sorted(folder.glob("*.lean"))]
    check(set(HERE.rglob("*.lean")) == {f for _, f in files}, "unexpected local Lean files")
    for ns, file in files:
        key = ns + "." + file.stem
        check(re.fullmatch(r"[A-Z][A-Za-z0-9]*", file.stem), file)
        data = file.read_bytes()
        code = data.decode()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        check(not BANNED.search(plain), key + " contains a disallowed token")
        check(re.findall(r"^namespace (.*)", plain, re.M) == [ns], key + " namespace")
        check(all(x in {"maxHeartbeats 850000", "maxHeartbeats 130000", "maxRecDepth 4500",
                        "synthInstance.maxHeartbeats 160000"}
                  for x in re.findall(r"set_option ([^\n]+)", plain)), key + " options")
        attributes = re.findall(r"attribute .+", plain)
        expected = []
        check(attributes == expected, key + " attributes")
        declared = [ns + "." + x for x in DECL.findall(plain)]
        names = re.findall(r"^#print axioms (\S+)$", plain, re.M)
        check(declared and declared == names and len(names) == len(set(names)), key + " queries")
        texts[key] = data
        meta["graph"][key] = CAT["project_imports"](data)
        meta["sources"][key] = [str(file.relative_to(HERE)), digest(data)]
        queries[key] = names
    graph = meta["graph"]
    ordered = list(TopologicalSorter(graph).static_order())
    check(set(ordered) == set(texts), "unresolved imports " + str(set(ordered) - set(texts)))
    reach = {ENTRY}
    for name in reversed(ordered):
        if name in reach:
            reach.update(graph[name])
    check(reach == set(texts), "unreachable sources " + str(set(texts) - reach))
    names = sum(queries.values(), [])
    check(len(set(names)) == len(names), "duplicate declarations")
    meta["queries"] = queries
    print(f"Local {len(queries)} modules, {len(names)} reports, manifest {digest(dump(meta))}",
          flush=True)
    return queries


def reports(name, output, expected):
    rest = REPORT.sub("", output).strip()
    check(not rest, name + " extra diagnostics\n" + rest[-1400:])
    found = {}
    for k, v in REPORT.findall(output):
        bucket = [s.strip() for s in v.split(",")] if v else []
        check(k not in found and len(set(bucket)) == len(bucket), name + " duplicate " + k)
        check(set(bucket) <= ALLOWED, name + " unexpected axiom " + v)
        found[k] = sorted(bucket)
    check(found and set(found) == set(expected), name + " missing or extra reports")
    return found


def compiler():
    lean = Path(sp.check_output(["elan", "which", "lean"], text=True).strip()).resolve()
    version = sp.check_output([lean, "--version"], text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94," in version, version)
    project = HERE.parent / "mass_gap_formal_20261227"
    pin = CAT["pinned"]
    lock = pin((project / "lake-manifest.json").read_bytes(),
               "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
               "Lake dependency lock")
    libs = []
    for pkg in json.loads(lock)["packages"]:
        d = project / ".lake/packages" / pkg["name"]
        rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=d, text=True).strip()
        check(rev == pkg["rev"], "incorrect dependency " + pkg["name"])
        directory = (d / ".lake/build/lib/lean").resolve()
        # Cli is a Lake tool dependency. Its revision is pinned even when
        # these mathematical modules have no import of its Lean library.
        if pkg["name"] != "Cli" or directory.is_dir():
            libs.append(directory)
    check(all(x.is_dir() for x in libs) and any((x / "Mathlib.olean").is_file() for x in libs),
          "build the pinned Lake libraries, including Mathlib.olean")
    print(version, flush=True)
    return lean, libs


def environment(dirs):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, dirs)), LEAN_NUM_THREADS="1")
    return env


def stage_sources(stage, texts, libs):
    stage.mkdir(parents=True, exist_ok=False)
    (stage / "reports").mkdir()
    prefixes = {name.split(".")[0] for name in texts}
    for lib in libs:
        for p in prefixes:
            check(not (lib / p).exists() and not (lib / (p + ".olean")).exists(),
                  f"unexpected project prefix {p} in {lib}")
    for name, data in texts.items():
        f = stage / path(name)
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(data)


def import_objects(stage, texts, source, names):
    """Take only the specified closure. The kernel stage still checks proof dependencies."""
    for n in names:
        src = source / path(n)
        obj = source / path(n, ".olean")
        check(src.is_file() and src.read_bytes() == texts[n], f"source mismatch for {n}")
        check(obj.is_file() and obj.stat().st_size, f"missing object for {n}")
        shutil.copyfile(obj, stage / path(n, ".olean"))
    print(f"Using {len(names)} objects supplied in {source}", flush=True)


def compile_one(stage, lean, libs, name, queries=None):
    src = path(name)
    obj = src.with_suffix(".olean")
    options = ["-j1", "--trust=0"]
    if queries:
        options.append("-DwarningAsError=true")
    proc = sp.run([lean, *options, "-o", obj, src], cwd=stage, env=environment([stage, *libs]),
                  timeout=21600, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    out = proc.stdout
    (stage / "reports" / (name + ".log")).write_text(out)
    check(not proc.returncode and "declaration uses 'sorry'" not in out and
          (stage / obj).is_file(), f"{name}, exit {proc.returncode}\n{out[-2800:]}")
    return reports(name, out, queries) if queries else {}


def build(stage, lean, libs, meta, inherited, jobs):
    graph = meta["graph"]
    check(all(set(graph[m]) <= inherited for m in inherited), "incomplete inherited closure")
    (stage / "reused.txt").write_text("".join(s + "\n" for s in sorted(inherited)))
    ts = TopologicalSorter({m: [n for n in deps if n not in inherited]
                            for m, deps in graph.items() if m not in inherited})
    ts.prepare()
    todo, readings = {}, {}
    count = len(inherited)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ts.is_active():
            for name in ts.get_ready():
                q = meta.get("queries", {}).get(name)
                todo[pool.submit(compile_one, stage, lean, libs, name, q)] = name
            for job in wait(todo, return_when=FIRST_COMPLETED).done:
                name = todo.pop(job)
                try:
                    result = job.result()
                except BaseException:
                    for future in todo:
                        future.cancel()
                    raise
                check(not readings.keys() & result.keys(), "duplicate report")
                readings.update(result)
                ts.done(name)
                count += 1
                print(count, name, len(result), flush=True)
    check(count == len(graph), "missing modules")
    print(f"Checked {count} modules, {count - len(inherited)} compiled here", flush=True)
    if "queries" in meta:
        names = sorted(readings)
        (stage / "PublicCheck.lean").write_text(
            f"import {ENTRY}\n\n" + "".join(f"#print axioms {n}\n" for n in names))
        joint = compile_one(stage, lean, libs, "PublicCheck", names)
        check(joint == readings, "joint report mismatch")
        (stage / "readings.json").write_bytes(dump(joint))
        print(f"PASS {len(names)} individual and joint reports, {digest(dump(joint))}", flush=True)

def roster(queries):
    result = {}
    for name, names in queries.items():
        ns, stem = name.split(".")
        code = (FOLDERS[ns] / (stem + ".lean")).read_text()
        kinds = re.findall(r"^(theorem|def|abbrev|structure|inductive) (\S+)", code, re.M)
        check([ns + "." + x for _, x in kinds] == names, name)
        for (kind, _), n in zip(kinds, names):
            result[n] = f"{name} {kind} {n}\n"
    return "".join(result[n] for n in sorted(result)).encode()


def program(raw, queries):
    """Keep the pinned GoT statement, theorem and kernel checks, add the new roots."""
    txt = raw.decode()
    names = sorted(sum(queries.values(), []))
    check(all(re.fullmatch(r"MassBridge\.[A-Za-z0-9_'.]+", s) for s in names), "unhandled name")

    edits = [
        ("def entry := " + chr(96) + "GapOfTheory",
         "def entry := " + chr(96) + ENTRY),
        ("  let all ← closure s.info (theoremName :: literals)",
         """  let some result := s.info[`MassBridge.verified]? | refuse "no wrapper"
  unless (result matches .thmInfo _) && result.levelParams.isEmpty &&
      result.type == mkConst `MassBridge.Claim do refuse "wrapper type"
  let some claim := s.info[`MassBridge.Claim]? | refuse "missing claim"
  unless (claim matches .defnInfo _) && claim.levelParams.isEmpty &&
      claim.type == mkSort .zero do refuse "the claim must be a closed proposition"
  let .defnInfo ci := claim | refuse "missing definition"
  unless ci.value == mkApp2 (mkConst `And) (mkConst `MassBridge.ScaleTest)
      (mkApp2 (mkConst `And) (mkConst `MassBridge.CompactnessTest)
        (mkApp2 (mkConst `And) (mkConst `MassBridge.CommonSelection)
          (mkConst `MassBridge.ReflectionTest))) do refuse "claim conjunction"
  for (tn, cn) in [(`MassBridge.scale_test, `MassBridge.ScaleTest),
      (`MassBridge.compactness_test, `MassBridge.CompactnessTest),
      (`MassBridge.common_selection, `MassBridge.CommonSelection),
      (`MassBridge.reflection_test, `MassBridge.ReflectionTest)] do
    let some thm := s.info[tn]? | refuse "missing component proof"
    unless (thm matches .thmInfo _) && thm.levelParams.isEmpty &&
        thm.type == mkConst cn do refuse s!"wrong type {tn}"
    let some component := s.info[cn]? | refuse "missing component"
    unless (component matches .defnInfo _) && component.levelParams.isEmpty &&
        component.type == mkSort .zero do refuse s!"component type {cn}"
  for (target, mode) in [(`MassBridge.Native.selection, 0), (`MassBridge.FaceInputs.time, 1),
      (`MassBridge.ActualInputs.bounds, 2), (`MassBridge.FaceInputs.period_transfer, 3)] do
    let some leaf := s.info[target]? | refuse "missing implication"
    unless (leaf matches .thmInfo _) && leaf.levelParams.isEmpty do refuse "implication theorem"
    let .forallE _ tr rest _ := leaf.type | refuse "trajectory binder"
    unless tr == mkConst `LatticeGap.Trajectory do refuse "trajectory"
    let .forallE _ d more _ := rest | refuse "notes binder"
    unless d == mkApp (mkConst `LatticeDag.BoundsSplit.Notes) (mkBVar 0) do refuse "notes"
    let .forallE _ next rem _ := more | refuse "third binder"
    if mode == 3 then
      unless next == mkApp (mkConst `LatticeDag.BoundsSplit.Notes) (mkBVar 1) do refuse "zero notes"
    else
      unless next == mkApp (mkConst `LatticeGap.Renormalization) (mkBVar 1) do refuse "ordinary fields"
    let .forallE _ a tail _ := rem | refuse "fourth binder"
    let .forallE _ b goal _ := tail | refuse "fifth binder"
    let t := mkBVar 4
    let z := mkBVar 3
    let r := mkBVar 2
    if mode == 0 then
      unless a == mkApp2 (mkConst `MassBridge.Native) (mkBVar 2) (mkBVar 1) do refuse "native"
      unless b == mkApp3 (mkConst `LatticeDag.Ordered.Near) (mkBVar 3)
          (mkApp2 (mkConst `LatticeGap.Xi.corrA) (mkBVar 3) (mkBVar 1))
          (mkApp2 (mkConst `LatticeDag.Ordered.corrAO) (mkBVar 3)
            (mkApp2 (mkConst `MassBridge.restore) (mkBVar 3) (mkBVar 2))) do refuse "pointwise contact"
      unless goal == mkApp (mkConst `Nonempty [Level.succ Level.zero])
          (mkApp2 (mkConst `LatticeGap.Selection) t r) do refuse "selection"
    else if mode == 2 then
      unless b == mkApp4 (mkConst `MassBridge.ActualInputs) (mkBVar 3)
          (mkBVar 2) (mkBVar 1) (mkBVar 0) do refuse "estimate hypotheses"
      unless goal == mkApp2 (mkConst `And)
          (mkApp2 (mkConst `LatticeDag.FixedPeriodBound) t r)
          (mkApp2 (mkConst `LatticeDag.LimitBound) t r) do refuse "estimates"
    else
      unless a == mkApp2 (mkConst `MassBridge.FaceInputs) (mkBVar 2) (mkBVar 1) do refuse "faces"
      if mode == 1 then
        unless b == mkApp3 (mkConst `MassBridge.Beside) (mkBVar 3)
            (mkBVar 1) (mkBVar 2) do refuse "pair comparison"
        unless goal == mkApp3 (mkConst `MassBridge.TimeGram) t z r do refuse "time positive"
      else
        unless b == mkApp3 (mkConst `MassBridge.PeriodAgreement) (mkBVar 3)
            (mkBVar 2) (mkBVar 1) do refuse "strong comparison"
        unless goal == mkApp2 (mkConst `LatticeDag.Ordered.ReflectionPositiveO) t r do refuse "B4"
  let mut extra := []
  for line in ← IO.FS.lines "roots.txt" do
    let [moduleName, kind, name] := line.splitOn " " | refuse "malformed root"
    let n := name.toName
    unless s.origin[n]? == some moduleName.toName do refuse s!"wrong origin of {n}"
    let some c := s.info[n]? | refuse s!"undeclared {n}"
    match kind, c with
    | "theorem", .thmInfo _ | "def", .defnInfo _ | "abbrev", .defnInfo _
      | "structure", .inductInfo _ | "inductive", .inductInfo _ => pure ()
    | _, _ => refuse s!"wrong declaration kind of {n}"
    extra := n :: extra
  unless extra.contains `MassBridge.verified &&
      extra.contains `MassBridge.Claim &&
      extra.contains `MassBridge.ScaleTest &&
      extra.contains `MassBridge.scale_test &&
      extra.contains `MassBridge.CompactnessTest &&
      extra.contains `MassBridge.compactness_test &&
      extra.contains `MassBridge.CommonSelection &&
      extra.contains `MassBridge.common_selection &&
      extra.contains `MassBridge.ReflectionTest &&
      extra.contains `MassBridge.reflection_test &&
      extra.contains `MassBridge.Floor.window &&
      extra.contains `MassBridge.physical_small &&
      extra.contains `MassBridge.beta_small &&
      extra.contains `MassBridge.sqrt_small &&
      extra.contains `MassBridge.rootSchedule &&
      extra.contains `MassBridge.scheduled &&
      extra.contains `MassBridge.actual_powers &&
      extra.contains `MassBridge.Residual.fast &&
      extra.contains `MassBridge.Residual.unpriced &&
      extra.contains `MassBridge.Residual.no_reference &&
      extra.contains `MassBridge.segment_perturbation &&
      extra.contains `MassBridge.heat_envelope &&
      extra.contains `MassBridge.same_time &&
      extra.contains `MassBridge.own_bound &&
      extra.contains `MassBridge.vacuum_factor &&
      extra.contains `MassBridge.join_restore &&
      extra.contains `MassBridge.stretch_physical &&
      extra.contains `MassBridge.positive_end &&
      extra.contains `MassBridge.along_eq &&
      extra.contains `MassBridge.signed_probe &&
      extra.contains `MassBridge.placed_cost &&
      extra.contains `MassBridge.packet_times &&
      extra.contains `MassBridge.real_response &&
      extra.contains `MassBridge.sharp_form &&
      extra.contains `MassBridge.plane_matrix &&
      extra.contains `MassBridge.coordinate_form &&
      extra.contains `MassBridge.FaceEstimate &&
      extra.contains `MassBridge.SiteEstimate.faces &&
      extra.contains `MassBridge.FaceEstimate.upper &&
      extra.contains `MassBridge.massive_period &&
      extra.contains `MassBridge.pair_positive &&
      extra.contains `MassBridge.mass_perm &&
      extra.contains `MassBridge.grid_move &&
      extra.contains `MassBridge.ordered_cell &&
      extra.contains `MassBridge.priced_bounds &&
      extra.contains `MassBridge.ordered_word_bounds &&
      extra.contains `MassBridge.contact_price &&
      extra.contains `MassBridge.active_word_bounds &&
      extra.contains `MassBridge.massive_bounds &&
      extra.contains `MassBridge.ActualInputs.bounds &&
      extra.contains `MassBridge.ActualInputs.selection &&
      extra.contains `MassBridge.actual_numbers &&
      extra.contains `MassBridge.readings_separate &&
      extra.contains `MassBridge.covered_apart &&
      extra.contains `MassBridge.patch_family &&
      extra.contains `MassBridge.extract_generators &&
      extra.contains `MassBridge.common_cutoffs &&
      extra.contains `MassBridge.common_periods &&
      extra.contains `MassBridge.off_diagonal_compactness &&
      extra.contains `MassBridge.Native.bounds &&
      extra.contains `MassBridge.Native.selection &&
      extra.contains `MassBridge.apart_iff &&
      extra.contains `MassBridge.cone_limit &&
      extra.contains `MassBridge.match_quadratic &&
      extra.contains `MassBridge.generate_rows &&
      extra.contains `MassBridge.all_period &&
      extra.contains `MassBridge.AllApart.positive &&
      extra.contains `MassBridge.TimeGram.exact &&
      extra.contains `MassBridge.FaceInputs.time &&
      extra.contains `MassBridge.FaceInputs.positive &&
      extra.contains `MassBridge.FaceInputs.involution &&
      extra.contains `MassBridge.compare_all &&
      extra.contains `MassBridge.FaceInputs.period_transfer &&
      extra.contains `MassBridge.FaceInputs.fixed_family &&
      extra.contains `MassBridge.FaceInputs.zero_time &&
      extra.contains `MassBridge.FaceInputs.together do refuse "missing claim or proof"
"""
         "  for m in verified.toList do\n"
         "    unless s.modules.contains m do refuse s!\"missing module {m}\"\n"
         "  let all ← closure s.info (theoremName :: literals ++ extra)"),
        ("  return 0\n", '  IO.println s!"PASS MassBridge.verified : MassBridge.Claim and {extra.length} local roots"\n'
                         '  return 0\n'),
    ]
    for old, new in edits:
        check(txt.count(old) == 1, "pinned replay edit " + old)
        txt = txt.replace(old, new)
    return txt.encode()


def replay(stage, lean, libs, texts, raw, queries):
    with tempfile.TemporaryDirectory() as temp:
        clean = Path(temp)
        apart = clean / "apart"
        for n in ("GoT.Defs", "GoT.Stmt.Root"):
            src = path(n)
            (apart / src).parent.mkdir(parents=True, exist_ok=True)
            (apart / src).write_bytes(texts[n])
            obj = src.with_suffix(".olean")
            sp.run([lean, "-j1", "--trust=0", "-o", obj, src], cwd=apart,
                   env=environment([apart, *libs]), timeout=3600, check=True)
            check((apart / obj).read_bytes() == (stage / obj).read_bytes(), "statement mismatch " + n)
        (clean / "modules.txt").write_text("".join(n + "\n" for n in sorted(texts)))
        driver = program(raw, queries)
        roots = roster(queries)
        (clean / "roots.txt").write_bytes(roots)
        (stage / "roots.txt").write_bytes(roots)
        (stage / "Replay.lean").write_bytes(driver)
        (clean / "Replay.lean").write_bytes(driver)
        print(f"Replaying all local roots with GoT, driver {digest(driver)}", flush=True)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_ABORT_ON_PANIC="1")
        r = sp.run([lean, "--run", "Replay.lean", stage, apart, "modules.txt",
                    lean.parents[1] / "lib/lean", *libs], cwd=clean, env=env,
                   text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=21600)
        print(r.stdout, flush=True)
        (stage / "kernel.log").write_text(r.stdout)
        check(r.returncode == 0 and
              "the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root" in r.stdout and
              f"PASS MassBridge.verified : MassBridge.Claim and {sum(map(len, queries.values()))} local roots"
              in r.stdout, "kernel replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--out", type=Path, help="new output directory for this run")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true")
    mode.add_argument("--build-inputs-only", action="store_true",
                      help="stop at the lattice dependency closure")
    mode.add_argument("--replay-only", type=Path, help="kernel audit of given objects only")
    src = parser.add_mutually_exclusive_group()
    src.add_argument("--got-objects", type=Path, help="2,107 historical objects and sources")
    src.add_argument("--input-objects", type=Path, help="3,290 verified inputs and sources")
    a = parser.parse_args()
    check(a.jobs > 0, "positive job count required")
    check(not (a.build_inputs_only and a.input_objects), "no new build requested")
    check(not ((a.sources_only or a.replay_only) and (a.got_objects or a.input_objects or a.out)),
          "unexpected input or output option")
    texts, meta, old, raw = CAT["inputs"]()
    base = set(texts)
    if not a.build_inputs_only:
        queries = local(texts, meta)
        print("Driver", digest(program(raw, queries)), "roster", digest(roster(queries)))
    if a.sources_only:
        return
    lean, libs = compiler()
    if a.replay_only:
        root = a.replay_only.resolve()
        check((root / "manifest.json").read_bytes() == dump(meta), "replay manifest")
        for n in texts:
            check((root / path(n)).read_bytes() == texts[n], "source mismatch " + n)
        replay(root, lean, libs, texts, raw, queries)
        return
    with tempfile.TemporaryDirectory() as tmp:
        root = a.out.resolve() if a.out else Path(tmp) / "build"
        stage_sources(root, texts, libs)
        (root / "manifest.json").write_bytes(dump(meta))
        inherited = set()
        if a.got_objects or a.input_objects:
            inherited = old if a.got_objects else base
            import_objects(root, texts, a.got_objects or a.input_objects, inherited)
        build(root, lean, libs, meta, inherited, a.jobs)
        if not a.build_inputs_only:
            replay(root, lean, libs, texts, raw, queries)


if __name__ == "__main__":
    main()
