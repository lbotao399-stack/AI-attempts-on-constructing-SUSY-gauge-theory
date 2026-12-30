"""Verify the native reconstruction, sector laws and central disintegrations."""
import argparse
from graphlib import TopologicalSorter
import os
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_local_cyclicity_20261230"
SCRIPT = "226e1d876c93966abbb3ee68be490ec6513f3ba6383d36e3bda7968ee51b1065"
PINS = "36d55984b5e244a4fdee8ef452577d1feeb9f848a7d28b8c7a95ff8490645650"
LIST = "50748dd2658ef53c1d692f4873b423b7820a1e19e8105b78590f7331ac22cbee"
UPSTREAM = "ac38aabfec4dc519a82d8e446fb0f4e927931344b6d383e6d2e222d9271966a0"
SPACES = {
    "AvgClaim": "ReconstructedSectors",
    "AvgNative": "ReconstructedSectors",
    "ChsClaim": "ReconstructedSectors",
    "ChsEnd": "ReconstructedSectors",
    "ClkClaim": "ReconstructedSectors",
    "ClkEnd": "ReconstructedSectors",
    "ClkWord": "ReconstructedSectors",
    "ClsNative": "ReconstructedSectors",
    "ClsVacua": "ReconstructedSectors",
    "CptwClaim": "SourcedLimits",
    "CptwEnd": "SourcedLimits",
    "CptwLimit": "SourcedLimits",
    "CptwMeasure": "SourcedLimits",
    "CptwRow": "SourcedLimits",
    "CutClaim": "ReconstructedSectors",
    "CutEnd": "ReconstructedSectors",
    "DtrBounds": "SourcedLimits",
    "DtrClaim": "SourcedLimits",
    "DtrCover": "SourcedLimits",
    "DtrDense": "SourcedLimits",
    "DtrDual": "SourcedLimits",
    "DtrEnd": "SourcedLimits",
    "DtrPass": "SourcedLimits",
    "DtrSuff": "SourcedLimits",
    "DtrSum": "SourcedLimits",
    "EvcClaim": "SourcedLimits",
    "EvcEnd": "SourcedLimits",
    "FaeChoice": "SourcedLimits",
    "FaeClaim": "SourcedLimits",
    "FaeEnd": "SourcedLimits",
    "FaeFamily": "SourcedLimits",
    "FaeFill": "SourcedLimits",
    "FaeInput": "SourcedLimits",
    "FaeRead": "SourcedLimits",
    "FaeRestore": "SourcedLimits",
    "FaeTail": "SourcedLimits",
    "FamClaim": "ReconstructedSectors",
    "FamEnd": "ReconstructedSectors",
    "FamFinal": "ReconstructedSectors",
    "FamMake": "ReconstructedSectors",
    "FamTest": "ReconstructedSectors",
    "JctClaim": "ReconstructedSectors",
    "JctEnd": "ReconstructedSectors",
    "JctLaws": "ReconstructedSectors",
    "KrnClaim": "SourcedLimits",
    "KrnEnd": "SourcedLimits",
    "MnuAtoms": "SourcedLimits",
    "MnuClaim": "SourcedLimits",
    "MnuEnd": "SourcedLimits",
    "MnuLower": "SourcedLimits",
    "MnuMass": "SourcedLimits",
    "MnuReport": "SourcedLimits",
    "MnuResult": "SourcedLimits",
    "MnuScale": "SourcedLimits",
    "MnuSuff": "SourcedLimits",
    "MnuUpper": "SourcedLimits",
    "MshClaim": "ReconstructedSectors",
    "MshEnd": "ReconstructedSectors",
    "PsgAverage": "ReconstructedSectors",
    "PsgCharge": "ReconstructedSectors",
    "PsgClaim": "ReconstructedSectors",
    "PsgEnd": "ReconstructedSectors",
    "QntClaim": "ReconstructedSectors",
    "QntEnd": "ReconstructedSectors",
    "QntInput": "ReconstructedSectors",
    "QntJoint": "ReconstructedSectors",
    "QntLower": "ReconstructedSectors",
    "QntPair": "ReconstructedSectors",
    "RawClaim": "ReconstructedSectors",
    "RawEnd": "ReconstructedSectors",
    "RawTorus": "ReconstructedSectors",
    "ResClaim": "ReconstructedSectors",
    "ResEnd": "ReconstructedSectors",
    "ResSeries": "ReconstructedSectors",
    "ResStrong": "ReconstructedSectors",
    "RowActual": "ReconstructedSectors",
    "RowAgree": "ReconstructedSectors",
    "RowClaim": "ReconstructedSectors",
    "RowDetect": "ReconstructedSectors",
    "RowEnd": "ReconstructedSectors",
    "RowFinite": "ReconstructedSectors",
    "SelClaim": "ReconstructedSectors",
    "SelEnd": "ReconstructedSectors",
    "SelRead": "ReconstructedSectors",
    "SglChoice": "SourcedLimits",
    "SglClaim": "SourcedLimits",
    "SglDynamics": "SourcedLimits",
    "SglEnd": "SourcedLimits",
    "SglResolution": "SourcedLimits",
    "SglWard": "SourcedLimits",
    "SmrBound": "ReconstructedSectors",
    "SmrLimit": "ReconstructedSectors",
    "SupClaim": "ReconstructedSectors",
    "SupEnd": "ReconstructedSectors",
    "SupUnique": "ReconstructedSectors",
    "TubEnd": "ReconstructedSectors",
    "TubPair": "ReconstructedSectors",
    "TwnClaim": "ReconstructedSectors",
    "TwnEnd": "ReconstructedSectors",
    "TwnForm": "ReconstructedSectors",
    "TwnGram": "ReconstructedSectors",
    "TwnMotion": "ReconstructedSectors",
    "TwnOdd": "ReconstructedSectors",
    "TwnPrefix": "ReconstructedSectors",
    "TwnRead": "ReconstructedSectors"
}
CLAIMS = {
    "JctClaim": "42fcbf836cfb1044c217dd125e859ae6955416514a9462844fba69328233f4bf",
    "PsgClaim": "bacf5554582223a04f8d21cb1c226a9d68934905c6a8ba975968012fd28b7709",
    "AvgClaim": "3c89346617ea11adcbbf09793534206c4b9610e6311cba21f8fb5ba3c89aaef7",
    "ClkClaim": "06dd2cabe9c0ead82aaaf046a5d649cf8bdf9f8b1a03688b7c042df6074ee41e",
    "SelClaim": "46f348586ba46884682d9b4094715eebd1f82c3d515f4f3759faab19187074ab",
    "ResClaim": "8da9ec0a78b8db31e6e814ee48a15f352e176a6c9b71099d72fecb8199fdcd76",
    "RawClaim": "7abd2275003fe698aafcc2be204810bcbf7f90643b1bedbe3aafceacf7160f63",
    "ChsClaim": "e68a79dcda05399acdacfb6e0490a92d294f19320a76ac334cc02586da94f93b",
    "TwnClaim": "0b423c55e4709bfebbe3734e38e82c0c801333e804f238db80b65e4dd599bf0a",
    "RowClaim": "5f591a67f7a562009b6140972dbe76ecd6bc4ef158457b4e0da61e789457def9",
    "CutClaim": "cb7f22df2870f38656c0fc72521c67ee743aac788545c7fc254c81129268a924",
    "MshClaim": "6839c7f7df53689b6e756ee10d1d62ef54774cedfa58495e7a4762c1dcf0778a",
    "SupClaim": "4c31d8609ba62ffa3713a4ccdec6b6186b79fb116933508525a7955719de02be",
    "QntClaim": "1c0bc161e106b20e8298b6bc2951c34d19366bfbdec4e408d6af3badf2ebbeee",
    "QntPair": "464d49d6450ca3638c389369e46b59230a4b868cd4f021765dc42f11c2bc47d4",
    "FamClaim": "6f4807cc0a722b3560dbe6d105830ad98fb4932c3c04f887e9b41343f99875ff",
    "FamTest": "8bebfc8502fa029b05996e2c6a9f5b612a2c99acfdb36c135aa343e59ca0d70d",
    "SglClaim": "93c286bb5fa5d5ec73f62be12ca71f36948b09b2146e041190ebb22f1986304d",
    "KrnClaim": "862b17d2b606f3f2ffbed0fec192621fc2cfb1e8e4ef4f60e3d5958c2c466e22",
    "DtrClaim": "35a80536e350da8cbd5228c1597482b81b162bdb4ab1c43f60d11088d2b7f0d5",
    "CptwClaim": "75cd80d86304e0011747a3d1b1d3417240622b16ef5a21077c784419253e9826",
    "EvcClaim": "446cb647c404550b490fec0bc4d2b6e7cca267f4669c0b1ae62fb1eaf0f9e22c",
    "MnuClaim": "d5ad7c3631646b1414f92a4fee01c6070ab64bd6846cca15d8a34ad2f3b5c90f",
    "MnuReport": "253a23c5caa1cbea705c7a69f27c732c4fcc07c4bdbcb5b9a879941b767c2ca9",
    "FaeClaim": "8c628794a7e5b13ddbcbe7ff1aa351b8118c6daf203bceaeb8a400989ad49035",
    "FaeInput": "349c099d9efa1020a84d6be76a1bc1f4409c5a06ce81047f5205584df0221dd1"
}
RESULTS = {
    "ReconstructedSectors.at_selection": "ReconstructedSectors.AtSelectionClaim",
    "ReconstructedSectors.auxiliary": "LatticeGap.Xi.AuxiliaryTransfer",
    "ReconstructedSectors.build": "ReconstructedSectors.BuiltClaim",
    "ReconstructedSectors.charge_pair": "ReconstructedSectors.ChargePairClaim",
    "ReconstructedSectors.charged": "ReconstructedSectors.ChargeClaim",
    "ReconstructedSectors.closed_part": "LatticeDag.ClosedPart",
    "ReconstructedSectors.common": "ReconstructedSectors.CommonClaim",
    "ReconstructedSectors.continuation": "LatticeGap.SectorContinuation",
    "ReconstructedSectors.disintegration": "LatticeGap.Disintegration",
    "ReconstructedSectors.dynamics": "ReconstructedSectors.DynamicsClaim",
    "ReconstructedSectors.events": "ReconstructedSectors.EventClaim",
    "ReconstructedSectors.expansion": "LatticeGap.SectorExpansion",
    "ReconstructedSectors.facts": "ReconstructedSectors.FactsClaim",
    "ReconstructedSectors.family_closed": "LatticeDag.FamilyClosed",
    "ReconstructedSectors.family_test": "ReconstructedSectors.FamilyClaim",
    "ReconstructedSectors.finite_strong": "ReconstructedSectors.FiniteStrongClaim",
    "ReconstructedSectors.lattice": "ReconstructedSectors.LatticeClaim",
    "ReconstructedSectors.laws": "ReconstructedSectors.LawsClaim",
    "ReconstructedSectors.limits": "ReconstructedSectors.LimitClaim",
    "ReconstructedSectors.model": "ReconstructedSectors.ModelClaim",
    "ReconstructedSectors.of_programme": "ReconstructedSectors.FromProgrammeClaim",
    "ReconstructedSectors.ordered_data": "ReconstructedSectors.OrderedDataClaim",
    "ReconstructedSectors.pair_lower": "ReconstructedSectors.PairClaim",
    "ReconstructedSectors.pairing": "ReconstructedSectors.PairingClaim",
    "ReconstructedSectors.projected": "ReconstructedSectors.ProjectedClaim",
    "ReconstructedSectors.pure_limit": "ReconstructedSectors.PureLimitClaim",
    "ReconstructedSectors.read": "ReconstructedSectors.ReadClaim",
    "ReconstructedSectors.rebuild": "ReconstructedSectors.RebuildClaim",
    "ReconstructedSectors.reduction": "ReconstructedSectors.ReductionClaim",
    "ReconstructedSectors.sampled": "ReconstructedSectors.StressClaim",
    "ReconstructedSectors.scalar_criterion": "ReconstructedSectors.ScalarClaim",
    "ReconstructedSectors.sectors": "ReconstructedSectors.SectorClaim",
    "ReconstructedSectors.selected": "ReconstructedSectors.SelectionClaim",
    "ReconstructedSectors.series": "ReconstructedSectors.SeriesClaim",
    "ReconstructedSectors.small_closed": "LatticeDag.SmallClosed",
    "ReconstructedSectors.strong": "ReconstructedSectors.StrongClaim",
    "ReconstructedSectors.tubes": "ReconstructedSectors.TubeClaim",
    "ReconstructedSectors.twins": "ReconstructedSectors.TwinsClaim",
    "ReconstructedSectors.vacua": "LatticeDag.VacuaLeaves",
    "SourcedLimits.almost_every": "SourcedLimits.EveryClaim",
    "SourcedLimits.batches": "SourcedLimits.BatchClaim",
    "SourcedLimits.cells": "SourcedLimits.CellClaim",
    "SourcedLimits.construct": "SourcedLimits.ConstructClaim",
    "SourcedLimits.detection": "SourcedLimits.DetectionClaim",
    "SourcedLimits.family_ae": "SourcedLimits.FamilyClaimAE",
    "SourcedLimits.from_readouts": "SourcedLimits.ReconstructClaim",
    "SourcedLimits.grids": "SourcedLimits.GridClaim",
    "SourcedLimits.joint": "SourcedLimits.JointClaim",
    "SourcedLimits.observable": "SourcedLimits.ObservableClaim",
    "SourcedLimits.programme_readings": "SourcedLimits.ProgrammeReadings",
    "SourcedLimits.reflection": "SourcedLimits.ReflectionClaim",
    "SourcedLimits.reports": "SourcedLimits.ReportClaim",
    "SourcedLimits.single": "SourcedLimits.SingleClaim",
    "SourcedLimits.smooth": "SourcedLimits.SmoothClaim",
    "SourcedLimits.transport": "SourcedLimits.TransportClaim"
}


def extend(base, path, entry, parent, spaces, table, claims, results, count, upstream_at):
    """Extend the replay chain, retaining its source checks and every old kernel test."""
    prev, api, texts, deps, client = base
    check, require = prev["checked"], prev["require"]
    # This table names the actual lattice and reconstruction sources under n1/research.
    # No import path is inferred from a user's Lean search path.
    upstream = check(path / "upstream.tsv", UPSTREAM).decode().splitlines()
    require(upstream.pop(0) == "module\tpath\tsha256" and len(upstream) == 734, "upstream list")
    require(upstream_at is None or re.fullmatch("[0-9a-f]{40}", upstream_at), "full commit ID")
    for row in upstream:
        m, name, h = row.split("\t")
        require(m not in texts and re.fullmatch(r"[A-Za-z0-9_.]+", m), m)
        require(re.fullmatch(r"[A-Za-z0-9_/]+\.lean", name) and
                not name.startswith("/") and Path(name).stem == m.split(".")[-1], name)
        if upstream_at is None:
            data = check(path.parent / name, h)
        else:
            # Only these named inputs are read at another revision. The digest stays mandatory.
            data = subprocess.check_output(
                ["git", "--no-replace-objects", "cat-file", "blob", upstream_at + ":n1/research/" + name],
                cwd=path, env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"})
            require(sha256(data).hexdigest() == h, name)
        plain = data.decode()
        if m == "Recon.Proof.TowerSmooth":
            # This exact pinned line is its only local notation.
            line = 'local notation "X" => Fin m → E4'
            require(plain.count(line) == 1, m)
            plain = plain.replace(line, "")
        if m == "Recon.Proof.Contraction1":
            # Exactly the pinned local notation for the complex inner product.
            line = 'local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y'
            require(plain.count(line) == 1, m)
            plain = plain.replace(line, "")
        imports, body = api["header"](api["code"](m, plain))
        require(not api["BANNED"].search(body), m)
        texts[m] = data
        deps[m] = [n for n in imports if n.split(".")[0] not in api["EXTERNAL"]]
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
    # Include the *whole* additional import graph of the claims, in topological order.
    # In particular SectorNodes imports the actual projection-cut construction.
    todo, support = list(claims), set()
    while todo:
        n = todo.pop()
        if n not in support:
            support.add(n)
            todo.extend(deps[n])
    order = TopologicalSorter({m: deps[m] for m in sorted(support)}).static_order()
    added = []
    for n in order:
        if n not in api["STATEMENT"]:
            api["STATEMENT"][n] = prev["digest"](texts[n])
            added.append(n)
    require(len(api["STATEMENT"]) == 2697, "statement support")

    s = client.decode()
    tick = chr(96)

    def patch(old, new):
        nonlocal s
        require(s.count(old) == 1, old)
        s = s.replace(old, new)

    patch("def entry := " + tick + parent, "def entry := " + tick + entry)
    prefix = "def statementModules := ["
    patch(prefix, prefix + ", ".join(tick + n for n in added) + ", ")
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


def prepare(upstream_at=None):
    script = PREVIOUS / "cyclic.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "FaeEnd", "TenEnd", SPACES, LIST, CLAIMS, RESULTS, (105, 319), upstream_at)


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
    parser.add_argument("--upstream-at", metavar="COMMIT",
                        help="read the pinned lattice modules from a local Git commit")
    args = parser.parse_args()
    prev, api, texts, deps, driver = prepare(args.upstream_at)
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
    print("PASS. Rebuilt 2697 statement and support modules apart. The ordered estimates, point data and dynamical hypotheses remain explicit.")


if __name__ == "__main__":
    main()
