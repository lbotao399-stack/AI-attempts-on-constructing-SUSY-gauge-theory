"""Check both parity dimensions in the mixture and in the sectors."""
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
PREVIOUS = HERE.parent / "overlap_short_states_20261231"
SCRIPT = "04f0803ec99f0caedf81aef13fb6b2f57802753fa3fe57d8253b64d6b3b360ac"
PINS = "bb46c2cce232f7d412283aa2d2ca90bf3e98126c80db05f622653ee53d2585eb"
LIST = "4ecf8ec756f6e5eaab2ac32f0b5a10f30aed69929437919e43cd352bd7329c37"
SPACES = {
    "PsdClaim": "ParitySectors",
    "PsdEnd": "ParitySectors",
    "PsdOrbit": "ParitySectors",
    "PsfClaim": "ParitySectors",
    "PsfEnd": "ParitySectors",
    "PsfSource": "ParitySectors",
    "PsmClaim": "ParitySectors",
    "PsmEnd": "ParitySectors",
    "PsnClaim": "ParitySectors",
    "PsnEnd": "ParitySectors",
    "PsnFlip": "ParitySectors",
    "PsnVanish": "ParitySectors"
}
CLAIMS = {
    "PsdClaim": "350ed071cde702d51606b8d00346ff4411a7e7d2adace66cd6249d5c33ed0065",
    "PsfClaim": "7c77bb37f5d018c68240dbe8a123002a4ae638b5418664c8ec0e7c7e29902ed0",
    "PsmClaim": "8e4b0e42c5a041b7a9f16409630afc9f08791b396d57001c678752ccaf13a176",
    "PsnClaim": "e9e93113e048d0c98a7cb97895f0ddcab91b5bcfe8e50e6f407584d1e1bd048e"
}
RESULTS = {
    "ParitySectors.charge": "ParitySectors.ChargeClaim",
    "ParitySectors.columns": "ParitySectors.ColumnClaim",
    "ParitySectors.from_short": "ParitySectors.ShortClaim",
    "ParitySectors.graded": "ParitySectors.GradedClaim",
    "ParitySectors.infinite": "ParitySectors.InfiniteClaim",
    "ParitySectors.mixture": "ParitySectors.MixtureClaim",
    "ParitySectors.sectors": "ParitySectors.SectorClaim",
    "ParitySectors.small_orbit": "ParitySectors.SmallOrbitClaim",
    "ParitySectors.small_wing": "ParitySectors.SmallWingClaim",
    "ParitySectors.source": "ParitySectors.SourceClaim",
    "ParitySectors.sym": "ParitySectors.SymClaim"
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
    require(len(api["STATEMENT"]) == 3270, "statement support")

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
    # Separate the initial individual tests from the tables. Each subsequent
    # extension adds rows to one table without nesting more do-blocks.
    head = "def checkEndpoints (s : Loaded) : IO Unit := do"
    previous = head.replace("checkEndpoints", "checkInitialEndpoints")
    first = "  for (n, tp) in (["
    marker = first + "(" + tick + "SectorLimit.orbit_bound,"
    if previous not in s:
        patch(head, previous)
        patch(marker, "\n" + head + "\n  checkInitialEndpoints s\n" + marker)
    start = head + "\n  checkInitialEndpoints s\n" + first
    rows = "".join(f"({tick}{n}, {tick}{tp}),\n    " for n, tp in results.items())
    patch(start, start + rows)
    program = s.encode()
    print(f"combined closure {len(texts)}, {len(targets)} new declarations, "
          f"kernel client {prev['digest'](program)}", flush=True)
    return prev, api, texts, deps, program


def prepare(upstream_at=None, family_at=None):
    script = PREVIOUS / "short.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"](upstream_at, family_at)
    return extend(base, HERE, "PsmEnd", "SrkEnd", SPACES, LIST, CLAIMS, RESULTS, (12, 37))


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
          "The spin, charge, parity and selection results passed.")


if __name__ == "__main__":
    main()
