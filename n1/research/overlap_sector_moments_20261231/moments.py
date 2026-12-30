"""Check the two and four point route to the sector limit and both coupling intervals."""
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
PREVIOUS = HERE.parent / "overlap_selected_columns_20261231"
SCRIPT = "7712dd30c2c4cd634d8d6a38caa4284db8edb4cad5a56be66c9e21d66a40c021"
PINS = "639ccb380897b626d44479c05fe374d44920291fb8ab63739b5f0aad722bfd11"
LIST = "b5eaa11b3e451a9a97a313fee6658b7b62c4269adb741479459ccd3e068d554d"
SPACES = {
    "HbsClaim": "SectorMoments",
    "HbsEnd": "SectorMoments",
    "HbsExpand": "SectorMoments",
    "HcnClaim": "SectorMoments",
    "HcnEnd": "SectorMoments",
    "HcnError": "SectorMoments",
    "HdcProj": "SectorMoments",
    "HdtClaim": "SectorMoments",
    "HdtEnd": "SectorMoments",
    "HgmClaim": "SectorMoments",
    "HgmEnd": "SectorMoments",
    "HgmPair": "SectorMoments",
    "HgmSum": "SectorMoments",
    "HgmWord": "SectorMoments",
    "HmtClaim": "SectorMoments",
    "HmtEnd": "SectorMoments",
    "HrtData": "SectorMoments",
    "HrtEnd": "SectorMoments",
    "HrtReturn": "SectorMoments",
    "HrtTargets": "SectorMoments",
    "HscClaim": "SectorMoments",
    "HscEnd": "SectorMoments",
    "HscSub": "SectorMoments",
    "HspBound": "SectorMoments",
    "HspCenter": "SectorMoments",
    "HspClaim": "SectorMoments",
    "HspFatou": "SectorMoments",
    "HspShift": "SectorMoments",
    "HsqFinite": "SectorMoments",
    "HsqMean": "SectorMoments"
}
CLAIMS = {
    "HbsClaim": "d7e36d65ab114381617e27db5d259d3cf2ce7bc9a0aee40c7089f9c11fd4dcd3",
    "HcnClaim": "dd02619ae9a3d955e4378ab232b078439ad7042626944b213beb56f94943ed06",
    "HdtClaim": "50aae42b763be2e0211de979a8b6edc195f661ff7d4c1673718dd79f3963c235",
    "HgmClaim": "3c706006523cd6961ba7cb1929e917d6ac1c96d058ee07ccb07852aaeefc0ab4",
    "HmtClaim": "56932b8b7d132cea0a41351d0e7ce30052a03e6a66252b0f01ce44d2b2fccf67",
    "HrtData": "5398606282f3eb5f4e493bde33af7dbeb98cfe18c9fb94d777a606e46591ceee",
    "HrtTargets": "b83ab949c9bdd283aefdce3c5984eabf1062d7d9940dd5c4de3fc3508a96ef7e",
    "HscClaim": "ec7fbf1931d4770e2cf1d334c9a2e7838c738cbd3bcffa3fb532e181f7fb7168",
    "HspClaim": "054f2e4718ffb2d91808ef6ceabfa6fff91e1df87c9614fc77dd38b125b4a71a"
}
RESULTS = {
    "SectorMoments.chosen": "SectorMoments.ChosenClaim",
    "SectorMoments.concentrate": "SectorMoments.ConcentrationClaim",
    "SectorMoments.decay": "SectorMoments.DecayClaim",
    "SectorMoments.from_moments": "SectorMoments.MixedClaim",
    "SectorMoments.moment_interval": "SectorMoments.MomentIntervalClaim",
    "SectorMoments.moment_massless": "SectorMoments.MomentZeroClaim",
    "SectorMoments.restore_inputs": "SectorMoments.ReturnClaim",
    "SectorMoments.route": "SectorMoments.RouteClaim",
    "SectorMoments.scaling": "SectorMoments.ScaleClaim",
    "SectorMoments.table": "SectorMoments.TableClaim",
    "SectorMoments.vacuum": "SectorMoments.VacuumClaim",
    "SectorMoments.variance": "SectorMoments.VarianceClaim"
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
    require(len(api["STATEMENT"]) == 3222, "statement support")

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
    script = PREVIOUS / "selected.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"](upstream_at, family_at)
    return extend(base, HERE, "HrtEnd", "DmtEnd", SPACES, LIST, CLAIMS, RESULTS, (30, 69))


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
          "The variance lemma and conditional sector and interval statements passed.")


if __name__ == "__main__":
    main()
