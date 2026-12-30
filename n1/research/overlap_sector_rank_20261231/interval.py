"""Check the sector rank, finite free-field tests and coupling-interval theorems."""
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
PREVIOUS = HERE.parent / "overlap_reconstructed_sectors_20261230"
SCRIPT = "32d70739d3cf3bd109144f5d44b4a9e6f8754197af9cdaa5cdbc6e7818d66d47"
PINS = "32708a087278acc2161de83af0cb576b92886738a3f8cad7f8884fcabb7c5b35"
LIST = "4517a57a55061101b6b34410c681c2558416511454cdffd761d908f1638e3dff"
UPSTREAM = "ec75373adc3ce538d3e3884f3d8f411732502267a9efd37d7a7804724f19b6d3"
SPACES = {
    "AeoClaim": "SourcedLimits",
    "AeoEnd": "SourcedLimits",
    "AeoOpen": "SourcedLimits",
    "AeoRead": "SourcedLimits",
    "AeoStrict": "SourcedLimits",
    "AeoTargets": "SourcedLimits",
    "RnkClaim": "SourcedLimits",
    "RnkEnd": "SourcedLimits",
    "RnkIndependent": "SourcedLimits",
    "RnkMatrix": "SourcedLimits",
    "RnkProbe": "SourcedLimits",
    "RnkSize": "SourcedLimits",
    "RnkTest": "SourcedLimits",
    "SfrAll": "SourcedLimits",
    "SfrClaim": "SourcedLimits",
    "SfrCompare": "SourcedLimits",
    "SfrData": "SourcedLimits",
    "SfrEnd": "SourcedLimits",
    "SfrEquations": "SourcedLimits",
    "SfrLattice": "SourcedLimits",
    "SfrNull": "SourcedLimits",
    "SfrOpen": "SourcedLimits",
    "SfrTargets": "SourcedLimits"
}
CLAIMS = {
    "AeoClaim": "83089f58598e479a16a3a73941c9f3693fe9a214fc7c897cc66db37ed691231d",
    "AeoTargets": "e56bc3441c0939b33c28833f4eb5abbd1412cb2339294150d90806847a2081fc",
    "RnkClaim": "ef98c45b8351740b31bde1127f361e176d276a2e9c819a48a67f2a276369d6a1",
    "RnkTest": "8aff27abe8d678693d7ca53e11d3bbc56c95658984ba6c6a32b82876dc534366",
    "SfrClaim": "a1f05e4c9dafccdf4907515e4a6d7cdc086a6309f8a7d1b677bbe76a594ca6f3",
    "SfrData": "063abc27e7012230ebf6eabf1e6131f84fc8566470e50e399fdb1a227f1dd523",
    "SfrTargets": "5573ac2449e2eff5bf455cab700d7f628639eb04bd29d963098d3b62569ae009"
}
RESULTS = {
    "SourcedLimits.field_equations_test": "SourcedLimits.EquationsClaim",
    "SourcedLimits.free_counts": "SourcedLimits.RanksClaim",
    "SourcedLimits.free_readings": "SourcedLimits.FreeReadingClaim",
    "SourcedLimits.input_comparison": "SourcedLimits.InputClaim",
    "SourcedLimits.native_certificates": "SourcedLimits.OpenProgrammeClaim",
    "SourcedLimits.null_from_sectors": "SourcedLimits.NullSectorClaim",
    "SourcedLimits.on_interval": "SourcedLimits.OpenIntervalClaim",
    "SourcedLimits.on_massless_interval": "SourcedLimits.MasslessIntervalClaim",
    "SourcedLimits.sector_bound": "SourcedLimits.BoundClaim",
    "SourcedLimits.sector_interval": "SourcedLimits.SectorIntervalClaim",
    "SourcedLimits.strict_interval": "SourcedLimits.StrictFinalClaim",
    "SourcedLimits.without_mixture_scaling": "SourcedLimits.TrimClaim",
    "SourcedLimits.zero_sector_interval": "SourcedLimits.ZeroSectorClaim"
}


def extend(base, path, entry, parent, spaces, table, claims, results, count, upstream_at):
    """Extend the replay chain, retaining its source checks and every old kernel test."""
    prev, api, texts, deps, client = base
    check, require = prev["checked"], prev["require"]
    # This table names the actual lattice and reconstruction sources under n1/research.
    # No import path is inferred from a user's Lean search path.
    upstream = check(path / "upstream.tsv", UPSTREAM).decode().splitlines()
    require(upstream.pop(0) == "module\tpath\tsha256" and len(upstream) == 10, "upstream list")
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
    require(len(api["STATEMENT"]) == 3193, "statement support")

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


def prepare(upstream_at=None):
    script = PREVIOUS / "junction.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"](upstream_at)
    return extend(base, HERE, "SfrEnd", "FaeEnd", SPACES, LIST, CLAIMS, RESULTS, (23, 53), upstream_at)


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
    print(f"PASS. Rebuilt {len(api['STATEMENT'])} statement and support modules apart. "
          "The ordered estimates, point data and dynamical hypotheses remain explicit.")


if __name__ == "__main__":
    main()
