"""Check the heat projection, the variance identity, fixed times and the one-decomposition criterion."""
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
PREVIOUS = HERE.parent / "overlap_sector_moments_20261231"
SCRIPT = "1ea5832ee5c32091bee6e8d2587dfba40e6833fe1020e8e9721d1ead1e612978"
PINS = "d9df8236ee3e8e0086052ce7fd6dea2f841f733f998c4b9e2d4e086c507c20d1"
LIST = "8173be1dc9f80f8aa791752eb91b0b841100c0c3c06a115bba3d6cf7af0ca388"
SPACES = {
    "TcrClaim": "HeatLimit",
    "TcrEnd": "HeatLimit",
    "TcrHeat": "HeatLimit",
    "TexCenter": "HeatLimit",
    "TexClaim": "HeatLimit",
    "TexCompact": "HeatLimit",
    "TexEnd": "HeatLimit",
    "TexFatou": "HeatLimit",
    "TexLimit": "HeatLimit",
    "TexNorm": "HeatLimit",
    "ThrClaim": "HeatLimit",
    "ThrEnd": "HeatLimit",
    "ThrTime": "HeatLimit",
    "ThrUpper": "HeatLimit",
    "ThtClaim": "HeatLimit",
    "ThtDense": "HeatLimit",
    "ThtEnd": "HeatLimit",
    "ThtJump": "HeatLimit",
    "ThtPhase": "HeatLimit",
    "ThtSpan": "HeatLimit",
    "TrfApply": "HeatLimit",
    "TrfData": "HeatLimit",
    "TrfEnd": "HeatLimit"
}
CLAIMS = {
    "TcrClaim": "070a424ce863da5facb2fe9f47b5a032d77fed7255b8083c0ce1b49c74e1112b",
    "TexClaim": "6313a6d7bc48f0341c5dda700f63b8cf4cac53fedb4104f34c8ded09cd72c300",
    "ThrClaim": "39f493258f2a02f46b19a0242e0267d0592e0386a87999f28a299d69d708706e",
    "ThtClaim": "4602d860b5d290309de04eb9cfca0246b5e87919bf482c69512b80d77855d581",
    "TrfData": "cb2aaa1a10abe39a6415793de1ec1ddb965b0cf68940042d430ded54a836000c"
}
RESULTS = {
    "HeatLimit.criterion": "HeatLimit.Criterion",
    "HeatLimit.fixed": "HeatLimit.FixedClaim",
    "HeatLimit.glb": "HeatLimit.InfimumClaim",
    "HeatLimit.grid": "HeatLimit.ToGridClaim",
    "HeatLimit.heat": "HeatLimit.HeatClaim",
    "HeatLimit.line": "HeatLimit.LineClaim",
    "HeatLimit.moments": "HeatLimit.ExactClaim",
    "HeatLimit.one": "HeatLimit.OneClaim",
    "HeatLimit.projected": "HeatLimit.ProjectedClaim",
    "HeatLimit.spread_limit": "HeatLimit.HeatSpreadClaim",
    "HeatLimit.variance_identity": "HeatLimit.VarianceIdentity"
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
    # Include the *whole* additional import graph of the claims, in topological order.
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
    require(len(api["STATEMENT"]) == 3227, "statement support")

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
    program = s.encode()
    print(f"combined closure {len(texts)}, {len(targets)} new declarations, "
          f"kernel client {prev['digest'](program)}", flush=True)
    return prev, api, texts, deps, program


def prepare(upstream_at=None, family_at=None):
    script = PREVIOUS / "moments.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"](upstream_at, family_at)
    return extend(base, HERE, "TrfEnd", "HrtEnd", SPACES, LIST, CLAIMS, RESULTS, (23, 63))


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
    parser.add_argument("--family-at", metavar="COMMIT",
                        help="read the eight scalar-shift and quarter-turn modules from a local Git commit")
    args = parser.parse_args()
    prev, api, texts, deps, driver = prepare(args.upstream_at, args.family_at)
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
    print(f"PASS. Rebuilt {len(api['STATEMENT'])} statement and support modules apart. "
          "The strong heat limit and sector variance identity passed. The grid result is conditional.")


if __name__ == "__main__":
    main()
