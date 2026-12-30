"""Verify reconstruction from moving smooth slabs and graded Euclidean densities."""
import argparse
import os
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_local_cyclicity_20261230"
SCRIPT = "226e1d876c93966abbb3ee68be490ec6513f3ba6383d36e3bda7968ee51b1065"
PINS = "36d55984b5e244a4fdee8ef452577d1feeb9f848a7d28b8c7a95ff8490645650"
LIST = "c7c843e798681776b347b14199f269e739abb464b33b2315226d0c372dd1cbde"
SPACES = {
    "ToVKClaim": "GapWords",
    "ToVKEnd": "GapWords",
    "ToVKForm": "GapWords",
    "ToVKSlice": "GapWords",
    "ToVKSpace": "GapWords",
    "ToVFClaim": "GapWords",
    "ToVFCut": "GapWords",
    "ToVFEnd": "GapWords",
    "ToVFExact": "GapWords",
    "ToVFLaws": "GapWords",
    "ToVLClaim": "GapWords",
    "ToVLEnd": "GapWords",
    "ToVLEntry": "GapWords",
    "ToVLPair": "GapWords",
    "VryChanging": "MovingSlabs",
    "VryClaim": "MovingSlabs",
    "VryConverse": "MovingSlabs",
    "VryCubes": "MovingSlabs",
    "VryEnd": "MovingSlabs",
    "VryFixed": "MovingSlabs",
    "VrySeq": "MovingSlabs",
    "VrySpan": "MovingSlabs",
    "FdChartClaim": "FieldReconstruction",
    "FdChartEnd": "FieldReconstruction",
    "FdChartGeometry": "FieldReconstruction",
    "FdChartOrdinary": "FieldReconstruction",
    "FdChartPhase": "FieldReconstruction",
    "FdChartReg": "FieldReconstruction",
    "FdChartWords": "FieldReconstruction",
    "NtvClaim": "CommonFields",
    "NtvEnd": "CommonFields"
}
CLAIMS = {
    "ToVKClaim": "8a5ba0f66f4a887de10486776e2f3e76b1799f3870e2d9b5e09f237ccf89fbf4",
    "ToVFClaim": "4a313638d69d9123cb0785aef69916ed09fdb2b20de7b2ecfcb2e8ead3fcc350",
    "ToVLClaim": "9017d91cc876dad59a8336f4fb32d1e0d93117246ac6d5afae376970fd27049c",
    "VryClaim": "063b6cf4f6bced63143b4b10bd239e6f6057dae47f3bcadb66e46f686bd12ca1",
    "FdChartClaim": "78dea6a5e23f501d71b554474f34bb13bedab69e8b8bbc6608945bb78cf7269d",
    "NtvClaim": "e120400eeb9f0fd7e782d45ede60e0dca2383f895d0d4354d9bdc5d7660264d5"
}
RESULTS = {
    "GapWords.bulk": "GapWords.SliceClaim",
    "GapWords.density": "GapWords.DensityClaim",
    "GapWords.profiles": "GapWords.ProfileClaim",
    "GapWords.frame": "GapWords.FrameClaim",
    "GapWords.source": "GapWords.SourceClaim",
    "MovingSlabs.converse": "MovingSlabs.ConverseClaim",
    "MovingSlabs.cubes": "MovingSlabs.CubesClaim",
    "MovingSlabs.controlled": "MovingSlabs.ChangeClaim",
    "FieldReconstruction.chart_cone": "FieldReconstruction.ChartConeClaim",
    "FieldReconstruction.chart_cover": "FieldReconstruction.ChartCoverClaim",
    "FieldReconstruction.chart_phase": "FieldReconstruction.ChartPhaseClaim",
    "FieldReconstruction.chart_regular": "FieldReconstruction.ChartRegularClaim",
    "CommonFields.from_density": "CommonFields.SourceFieldClaim"
}


def extend(base, path, entry, parent, spaces, table, claims, results, count):
    """Extend the replay chain, retaining its source checks and every old kernel test."""
    prev, api, texts, deps, client = base
    check, require = prev["checked"], prev["require"]
    for row in (path / "SHA256SUMS").read_text().splitlines():
        h, name = row.split("  ")
        require(Path(name).name == name, name)
        check(path / name, h)
    rows = check(path / "declarations.tsv", table).decode().splitlines()
    require(rows.pop(0) == "module\tkind\tdeclaration", "declaration header")
    targets = {}
    for r in rows:
        m, kind, n = r.split("\t")
        require(re.fullmatch("[A-Za-z][A-Za-z0-9]*", m) and kind in {"def", "theorem", "structure", "abbrev"}, r)
        require(re.fullmatch(re.escape(spaces[m]) + r"\.[\w.]+", n) and n not in targets, r)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {f.stem for f in path.glob("*.lean")}, "source set")
    require((len(local), len(targets)) == count and local.isdisjoint(texts), "new roots")
    for n in sorted(local):
        data = (path / prev["path_of"](n)).read_bytes()
        imports, body = api["header"](api["code"](n, data.decode()))
        require(not api["BANNED"].search(body), n)
        require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
        prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
        require(prints == [k for k, (m, _) in targets.items() if m == n], n)
        texts[n] = data
        deps[n] = [m for m in imports if m.split(".")[0] not in api["EXTERNAL"]]
    reachable, todo = set(), [entry]
    while todo:
        m = todo.pop()
        if m not in reachable:
            reachable.add(m)
            todo.extend(deps[m])
    require(reachable == texts.keys(), f"full import closure {texts.keys() - reachable}")
    require(results.keys() <= targets.keys(), "unlisted theorem")
    for n, h in claims.items():
        require(prev["digest"](texts[n]) == h, n)
        api["STATEMENT"][n] = h

    s = client.decode()
    tick = chr(96)

    def patch(old, new):
        nonlocal s
        require(s.count(old) == 1, old)
        s = s.replace(old, new)

    patch("def entry := " + tick + parent, "def entry := " + tick + entry)
    prefix = "def statementModules := ["
    patch(prefix, prefix + ", ".join(tick + n for n in claims) + ", ")
    prefix = "closure s.info ["
    patch(prefix, prefix + ", ".join(tick + n for n in results.values()) + ", ")
    prefix = "  let wanted : List (Name × Name × Nat) := ["
    kinds = {"theorem": 0, "def": 1, "structure": 2, "abbrev": 1}
    patch(prefix, prefix + "".join(f"\n    ({tick}{n}, {tick}{m}, {kinds[k]}),"
                                  for n, (m, k) in targets.items()))
    # Keep the elaborator depth independent of the number of new theorem tests.
    pairs = ",\n    ".join(f"({tick}{n}, {tick}{tp})" for n, tp in results.items())
    checks = f"""  for (n, tp) in ([{pairs}] : List (Name × Name)) do
    let some th := s.info[n]? | refuse s!"missing {{n}}"
    unless th.levelParams.isEmpty && th.type == mkConst tp do refuse s!"wrong type of {{n}}"
"""
    patch("  let some result := ", checks + "  let some result := ")
    # Keep the declaration table and endpoint checks in separate definitions.
    # Only the generated client changes. Every test and all of its inputs are retained.
    marker = "def main (args : List String)"
    start = s.index("  let wanted : List (Name × Name × Nat) := [")
    stop = s.index("  for (n, m, k) in wanted do", start)
    table_body = s[start:stop]
    s = s[:start] + "  let wanted := requested\n" + s[stop:]
    patch(marker, "def requested : List (Name × Name × Nat) :=\n" + table_body + "  wanted\n\n" + marker)
    start = s.index("  let some th := s.info[" + tick + "LocalStress.stress_from_one]")
    stop = s.index("  let all ← closure s.info", start)
    tests = s[start:stop]
    s = s[:start] + "  checkEndpoints s\n" + s[stop:]
    patch(marker, "def checkEndpoints (s : Loaded) : IO Unit := do\n" + tests + "\n" + marker)
    program = s.encode()
    print(f"combined closure {len(texts)}, {len(targets)} new declarations, "
          f"kernel client {prev['digest'](program)}", flush=True)
    return prev, api, texts, deps, program


def prepare():
    script = PREVIOUS / "cyclic.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "NtvEnd", "TenEnd", SPACES, LIST, CLAIMS, RESULTS, (31, 97))


def replay(api, lean, libs, stage, texts, deps, driver, jobs):
    """Recompile the closed statement graph in a fresh directory, then replay from the empty kernel."""
    with tempfile.TemporaryDirectory() as tmp:
        fresh = Path(tmp)
        apart = fresh / "statement"
        apart.mkdir()
        names = api["STATEMENT"]
        ensure = api["ensure"]
        ensure(all(set(deps[n]) <= names.keys() for n in names), "statement imports")
        count = api["compile_all"](lean, libs, apart, {n: texts[n] for n in names},
                                   {n: deps[n] for n in names}, jobs)
        ensure(count == len(names), "statement count")
        for n in names:
            obj = Path(*n.split(".")).with_suffix(".olean")
            ensure((apart / obj).read_bytes() == (stage / obj).read_bytes(), f"second object differs for {n}")
        print(f"Rebuilt and compared {count} statement and support modules apart.", flush=True)
        (fresh / "Replay.lean").write_bytes(driver)
        (fresh / "modules.txt").write_text("".join(n + "\n" for n in texts))
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        code, out = api["run"]([lean, "--run", "Replay.lean", stage, apart, "modules.txt",
                                lean.parents[1] / "lib/lean", *libs], fresh, {**env, "LEAN_ABORT_ON_PANIC": "1"})
        print(out)
        ensure(code == 0 and "\nreplay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms " in out, "replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--replay-only", type=Path, help="check supplied objects and recompile the statement files apart")
    args = parser.parse_args()
    prev, api, texts, deps, driver = prepare()
    require, path_of = prev["require"], prev["path_of"]
    require(args.jobs >= 1, "positive worker count required")
    if args.sources_only:
        return
    lean, libs = api["compiler"](args.lean), api["libraries"](args.library)
    for lib in libs:
        for m in texts:
            require(not (lib / path_of(m).with_suffix(".olean")).exists(), f"shadow {m}")
    with tempfile.TemporaryDirectory() as scratch:
        stage = Path(scratch)
        if args.replay_only:
            stage = args.replay_only.resolve()
            for m, data in texts.items():
                path = stage / path_of(m)
                require(path.read_bytes() == data and path.with_suffix(".olean").is_file(), m)
            print("Supplied proof objects. This option does not claim a fresh build.", flush=True)
        else:
            api["compile_all"](lean, libs, stage, texts, deps, args.jobs)
        replay(api, lean, libs, stage, texts, deps, driver, args.jobs)
    print("PASS. Rebuilt 237 statement and support modules apart. The listed analytic and physical hypotheses remain explicit.")


if __name__ == "__main__":
    main()
