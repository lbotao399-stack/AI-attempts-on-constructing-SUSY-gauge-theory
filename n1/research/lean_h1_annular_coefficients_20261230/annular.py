"""Build and kernel-replay the two annular coefficient implications with Lean 4.19.0."""
import argparse
import hashlib
import os
import json
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
GOT = HERE.parent / "gap_of_theory_20261227"
SCRIPT = "baf611be02df7abc741f77d559e564ea53e1c25e670203dd1139ef1b67b7ca02"
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
ROOT = HERE.parents[2]
UPSTREAM = "060a0138c8ee1ba0419927d7dede85dd800acac5ca5c0b8e15bcfe65741bf7d4"
CLAIM = "23c198f6a8115e4121d3de55cacee227a503a4b6a5a03463e7f6b59458533c1e"
ENTRY = "AnnularEndpoint"
STATEMENT = ["AnnularStatement"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, pin):
    data = path.read_bytes()
    require(digest(data) == pin, f"changed input {path}")
    return data


def path_of(module):
    return Path(*module.split(".")).with_suffix(".lean")


def sources(api):
    pins = json.loads((HERE.parent / "mass_gap_h1_native_point_transfer_20261228" / "sources.json").read_bytes())
    pins["XuGap.NativeOriginalB7PhysicalAnnulus947"] = {
        "path": "n1/research/mass_gap_actual_original_angular_primitive_unit_20261229/NativeOriginalB7PhysicalAnnulus947.lean",
        "sha256": "47693a703fa6a64ab3a2f61eb099b1f63054aa840b54b40b688b2047bb8191ea",
    }
    checked(HERE / "AnnularStatement.lean", CLAIM)
    upstream = {}
    rows = (HERE / "declarations.tsv").read_text().splitlines()
    require(rows.pop(0) == "module\tkind\tdeclaration", "declaration header")
    targets = {}
    for row in rows:
        m, kind, n = row.split("\t")
        require(re.fullmatch("Annular[A-Za-z]+", m), row)
        require(kind in {"theorem", "abbrev", "def", "structure", "inductive"}, row)
        require(re.fullmatch(r"XuGap\.AnnularTransfer\.[\w.]+", n) and n not in targets, row)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {s.stem for s in HERE.glob("*.lean")}, "unexpected proof file")
    require(len(local) == 12 and len(targets) == 37, "incomplete declaration list")
    deps, texts, todo = {}, {}, [ENTRY]
    while todo:
        n = todo.pop()
        if n in texts:
            continue
        if n in local:
            raw = (HERE / path_of(n)).read_bytes()
            imports, body = api["header"](api["code"](n, raw.decode()))
            require(not api["BANNED"].search(body), f"unapproved command in {n}")
            body = re.sub(r"(?m)^set_option (maxHeartbeats 900000|synthInstance.maxHeartbeats 250000)$", "", body)
            require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
            prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
            expected = [k for k, (m, _) in targets.items() if n == m]
            require(prints == expected, f"incorrect declarations in {n}")
        else:
            require(n in pins, f"unexpected import {n}")
            path = (ROOT / pins[n]["path"]).resolve()
            require(ROOT in path.parents, n)
            raw = checked(path, pins[n]["sha256"])
            upstream[n] = digest(raw)
            imports, _ = api["header"](re.sub(r"/-.*?-/|--[^\n]*", " ", raw.decode(), flags=re.S))
        texts[n] = raw
        deps[n] = [k for k in imports if k.split(".")[0] not in api["EXTERNAL"]]
        todo.extend(deps[n])
    lock = "".join(n + " " + upstream[n] + "\n" for n in sorted(upstream))
    require(len(upstream) == 1531 and digest(lock.encode()) == UPSTREAM, "source pin")
    require(set(texts) == local | set(upstream), "unreachable file")
    require(not set(deps[STATEMENT[0]]) & local, "claim uses local module")
    return texts, deps, targets


def client(api, targets):
    """Adapt the pinned client to a theorem whose statement is itself a definition."""
    program = checked(GOT / "Replay.lean", api["REPLAY_SHA"]).decode()

    def patch(old, new):
        nonlocal program
        require(program.count(old) == 1, old)
        program = program.replace(old, new)

    tick = chr(96)
    patch("def entry := " + tick + "GapOfTheory", "def entry := " + tick + ENTRY)
    patch("def theoremName := " + tick + "GoT.gapOfTheory",
          "def theoremName := " + tick + "XuGap.AnnularTransfer.verified")
    patch("def statement := " + tick + "GoT.Stmt.Root",
          "def statement := " + tick + "XuGap.AnnularTransfer.Target")
    patch("def goal := " + tick + "GoT.GapOfTheory\n", "")
    patch("def statementModules := [" + tick + "GoT.Defs, " + tick + "GoT.Stmt.Root]",
          "def statementModules := [" + tick + "AnnularStatement]")
    patch('  unless root.levelParams.isEmpty && root.value? == some (mkConst goal) do refuse s!"{statement} is not {goal}"',
          '  unless root.levelParams.isEmpty && root.isDefinition && root.type == mkSort .zero do refuse "expected Prop"')
    # Rebuild the independent statement against the exact upstream objects.
    # Check its closure excludes all the other new modules.
    local = sorted({m for m, _ in targets.values()})
    patch("unless !verified.contains m || statementModules.contains m",
          "unless !([" + ", ".join(tick + m for m in local) +
          "] : List Name).contains m || statementModules.contains m")
    kinds = {"theorem": 0, "abbrev": 1, "def": 1, "inductive": 2, "structure": 2}
    rows = ",\n    ".join(f"({tick}{n}, {tick}{m}, {kinds[k]})" for n, (m, k) in targets.items())
    checks = """  let wanted : List (Name × Name × Nat) := [
    """ + rows + """]
  for (n, m, k) in wanted do
    let some d := s.info[n]? | refuse s!"missing {n}"
    unless s.origin[n]? == some m do refuse s!"owner of {n}"
    let ok := if k == 0 then d.isTheorem else if k == 1 then d.isDefinition else
      match d with
      | .inductInfo _ => true
      | _ => false
    unless ok do refuse s!"kind of {n}"
  let all ← closure s.info (theoremName :: (wanted.map Prod.fst ++ literals))"""
    patch("  let all ← closure s.info (theoremName :: literals)", checks)
    return program.encode()


def replay(api, lean, libs, stage, texts, program):
    """Read all proof objects as data and check the union of their declared dependencies."""
    with tempfile.TemporaryDirectory() as fresh:
        fresh = Path(fresh)
        apart = fresh / "statement"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        for name in STATEMENT:
            src = path_of(name)
            (apart / src).parent.mkdir(parents=True, exist_ok=True)
            (apart / src).write_bytes(texts[name])
            code, out = api["run"]([lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src],
                                   apart, {**env, "LEAN_PATH": os.pathsep.join(map(str, [apart, stage, *libs]))})
            require(code == 0, f"statement file {name} {out[-3000:]}")
            checked(apart / src.with_suffix(".olean"), digest((stage / src.with_suffix(".olean")).read_bytes()))
        print("Independent statement recompilation matches.", flush=True)
        (fresh / "Replay.lean").write_bytes(program)
        (fresh / "modules.txt").write_text("".join(name + "\n" for name in texts))
        code, out = api["run"]([lean, "--run", "Replay.lean", stage, apart, "modules.txt",
                                lean.parents[1] / "lib/lean", *libs], fresh, {**env, "LEAN_ABORT_ON_PANIC": "1"})
        print(out)
        require(code == 0 and "replay: the kernel accepts XuGap.AnnularTransfer.verified : "
                "XuGap.AnnularTransfer.Target; axioms " in out, "replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--replay-only", type=Path, help="check supplied objects and recompile the statement files apart")
    args = parser.parse_args()
    require(args.jobs >= 1, "positive worker count required")
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        sha, name = row.split("  ")
        require(Path(name).name == name, name)
        checked(HERE / name, sha)
    checked(GOT / "verify.py", SCRIPT)
    api = runpy.run_path(str(GOT / "verify.py"))
    checked(api["PROJECT"] / "lake-manifest.json", MANIFEST)
    texts, deps, targets = sources(api)
    driver = client(api, targets)
    print(f"source closure {len(texts)}, declarations {len(targets)}, kernel client {digest(driver)}", flush=True)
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
            print("Replaying supplied objects. No proof build is claimed by this option.", flush=True)
        else:
            api["compile_all"](lean, libs, stage, texts, deps, args.jobs)
        replay(api, lean, libs, stage, texts, driver)
    print("PASS. The independent statement retains the finite coefficient hypotheses.")


if __name__ == "__main__":
    main()
