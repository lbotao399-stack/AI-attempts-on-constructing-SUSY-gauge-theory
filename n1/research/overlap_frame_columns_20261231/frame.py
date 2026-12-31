"""Check finite frame tests, the scalar shift, quarter turns and the two intervals."""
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
PREVIOUS = HERE.parent / "overlap_free_jets_20261231"
SCRIPT = "3354943db9f325cd7f4a2c52225b48c80f59e621c8462d05c8d3d6f8e7aa6a19"
PINS = "3042f1c71016d3fda98817ee5da0c316080b7117a67c5cc0626d70237c9adf4d"
LIST = "59be020f10718d589ccf045e232bf8a5085cab518fc212ff73f94dd680b32edb"
UPSTREAM = "77875ada7a95ccf34344a0985a17a1ff9deceebabf6ec299e8f1adbdef6e085f"
SPACES = {
    "AftRot": "FrameRotation",
    "AftShell": "FrameRotation",
    "AvFinite": "FrameRotation",
    "AvPolynomial": "FrameRotation",
    "AvProjection": "FrameRotation",
    "FixfAction": "FrameRotation",
    "FixfBasis": "FrameRotation",
    "FixfCharge": "FrameRotation",
    "FixfRecover": "FrameRotation",
    "FixfRescale": "FrameRotation",
    "FixfRotation": "FrameRotation",
    "FstClaim": "FrameRotation",
    "FstData": "FrameRotation",
    "FstEnd": "FrameRotation",
    "FstLists": "FrameRotation",
    "FstProof": "FrameRotation",
    "FstShift": "FrameRotation",
    "GthBounds": "FrameRotation",
    "GthFull": "FrameRotation",
    "GthTop": "FrameRotation",
    "PlyCore": "FrameRotation",
    "PlyLetters": "FrameRotation",
    "PlySpin": "FrameRotation",
    "QtfEnd": "FrameRotation",
    "QtfInputs": "FrameRotation",
    "QtfPoint": "FrameRotation",
    "QtfRestore": "FrameRotation",
    "QtfTargets": "FrameRotation",
    "ShcCriterion": "FrameRotation",
    "ShcMatrix": "FrameRotation",
    "ShcOriginal": "FrameRotation",
    "ShcProjection": "FrameRotation",
    "ShcSub": "FrameRotation",
    "ShcTests": "FrameRotation",
    "TrmIso": "FrameRotation",
    "TrmLimit": "FrameRotation",
    "TrmPair": "FrameRotation",
    "UsCompact": "FrameRotation",
    "UsFrame": "FrameRotation",
    "UsRebuild": "FrameRotation",
    "UsSelect": "FrameRotation"
}
CLAIMS = {
    "AftRot": "845faa95e84f56daaefad7ade6b99bcb8c882e918f176d99b046c2a7b24b05b1",
    "AftShell": "50906507dfa6e086df933efb8fb4debe699188de04a5fa797838fc1524cd2fef",
    "FstClaim": "0d4de12d367aee3d827c213ddbcca8081289b483a670785771979f1808289075",
    "FstData": "3d8661f475d1648767f8f5b7e5441a310895c995652c65bf7dfc8f21da803d83",
    "FstShift": "718a6b62c89ce6d34f191eaa74cc8b68e3404c925e706027f6aff9b9b5ca48ce",
    "GthTop": "ed23c8e7314f397f5d1365eecf41e2a37d1cf2491c98a835edff4d88e8fb2675",
    "QtfInputs": "369ae695cb606dba61792a294e374009bb4a582af832823b47f6fcba96566f9f",
    "QtfTargets": "a10a39f74ecb161db4087afeb3b2353cbb8fc275bb63a78c5902a80749c57605"
}
RESULTS = {
    "FrameRotation.charges": "FrameRotation.ChargeClaim",
    "FrameRotation.compact_samples": "FrameRotation.CompactClaim",
    "FrameRotation.frame": "FrameRotation.FrameClaim",
    "FrameRotation.growth": "FrameRotation.GrowthClaim",
    "FrameRotation.intertwiners": "FrameRotation.IntertwinerClaim",
    "FrameRotation.lists": "FrameRotation.ListsClaim",
    "FrameRotation.programme": "FrameRotation.FixedTrimClaim",
    "FrameRotation.quarter_interval": "FrameRotation.QuarterIntervalClaim",
    "FrameRotation.quarter_massless": "FrameRotation.QuarterZeroClaim",
    "FrameRotation.quarter_programme": "FrameRotation.TurnClaim",
    "FrameRotation.restore": "FrameRotation.RestoreClaim",
    "FrameRotation.shell": "FrameRotation.ShellClaim",
    "FrameRotation.shifted_interval": "FrameRotation.ShiftIntervalClaim",
    "FrameRotation.shifted_massless": "FrameRotation.ShiftZeroClaim"
}


def extend(base, path, entry, parent, spaces, table, claims, results, count, family_at):
    """Extend the replay chain, retaining its source checks and every old kernel test."""
    prev, api, texts, deps, client = base
    check, require = prev["checked"], prev["require"]
    # This table names the actual lattice and reconstruction sources under n1/research.
    # No import path is inferred from a user's Lean search path.
    upstream = check(path / "upstream.tsv", UPSTREAM).decode().splitlines()
    require(upstream.pop(0) == "module\tpath\tsha256" and len(upstream) == 8, "upstream list")
    require(family_at is None or re.fullmatch("[0-9a-f]{40}", family_at), "full commit ID")
    for row in upstream:
        m, name, h = row.split("\t")
        require(m not in texts and re.fullmatch(r"[A-Za-z0-9_.]+", m), m)
        require(re.fullmatch(r"[A-Za-z0-9_/]+\.lean", name) and
                not name.startswith("/") and Path(name).stem == m.split(".")[-1], name)
        if family_at is None:
            data = check(path.parent / name, h)
        else:
            # Only these named inputs are read at another revision. The digest stays mandatory.
            data = subprocess.check_output(
                ["git", "--no-replace-objects", "cat-file", "blob", family_at + ":n1/research/" + name],
                cwd=path, env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"})
            require(sha256(data).hexdigest() == h, name)
        plain = data.decode()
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
    require(len(api["STATEMENT"]) == 3209, "statement support")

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
    script = PREVIOUS / "jets.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"](upstream_at)
    return extend(base, HERE, "QtfEnd", "MfiEnd", SPACES, LIST, CLAIMS, RESULTS, (41, 166), family_at)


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
          "The frame tests are equivalent. All coupling intervals are conditional.")


if __name__ == "__main__":
    main()
