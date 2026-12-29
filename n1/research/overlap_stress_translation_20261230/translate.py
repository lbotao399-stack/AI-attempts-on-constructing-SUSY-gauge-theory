"""Build and kernel-replay the all-field stress translation law with Lean 4.19.0."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
GOT = HERE.parent / "gap_of_theory_20261227"
SCRIPT = "baf611be02df7abc741f77d559e564ea53e1c25e670203dd1139ef1b67b7ca02"
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
UPSTREAM = {
    "GoT.Defs": "d2638ef024f250ff79caca7730c4ebfb537a1ebbeca669d30977ea5e45cb9465",
    "GoT.Compat": "74ce41a524e5f6137c6ebd1e91eb06ecf84cbd087fb05174d6850076a076e4a8",
}
CLAIM = "51f99723641752678cb3ee01d4381565eb0e6c1c988b86d87708a08d2fec877f"
PLATEAU = "7418356ea76e9aad4eb8a792df63283c6cec15ec381c86e28ec08e3522b294b6"
ENTRY = "Plateau"
STATEMENT = ["GoT.Defs", "StressClaim", "OneClaim"]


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


def compare_fields(texts):
    """Match textual field types against the pinned original before elaboration."""
    def fields(name, mod, stop):
        s = texts[mod].decode().split(f"structure {name} (T : Theory) : Prop where\n")[1]
        body = re.sub(r"/-.*?-/", "", s.split(stop)[0], flags=re.S)
        rows = [part.strip() for part in re.split(r"\n(?=  \S)", body) if part.strip()]
        types = {r.split()[0]: " ".join(r.split()) for r in rows}
        require(len(types) == len(rows), "repeated field")
        return types

    original = fields("SYM", "GoT.Defs", "def MassGap")
    seed = fields("Seed", "StressClaim", "def Ward")
    rest = fields("Rest", "StressRest", "theorem assemble")
    stmt = texts["StressClaim"].decode().split("def Translates (T : Theory) : Prop :=")[1]
    conclusion = " ".join(stmt.split("def Claim")[0].split())
    require((len(original), len(seed), len(rest)) == (59, 15, 43), "interface size")
    require(not seed.keys() & rest.keys(), "overlapping premises")
    require(original == {**seed, **rest, "stress_charge": "stress_charge : " + conclusion},
            "original SYM fields differ")


def sources(api):
    rows = (HERE / "declarations.tsv").read_text().splitlines()
    require(rows.pop(0) == "module\tkind\tdeclaration", "declaration header")
    targets = {}
    for row in rows:
        m, kind, n = row.split("\t")
        require(re.fullmatch("[A-Za-z]+", m), row)
        require(kind in {"theorem", "abbrev", "def", "structure", "inductive"}, row)
        require(re.fullmatch(r"LocalStress\.[\w.]+", n) and n not in targets, row)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {s.stem for s in HERE.glob("*.lean")}, "unexpected proof file")
    require(len(local) == 30 and len(targets) == 88, "incomplete declaration list")
    checked(HERE / "StressClaim.lean", CLAIM)
    checked(HERE / "OneClaim.lean", PLATEAU)
    deps, texts, todo = {}, {}, [ENTRY]
    while todo:
        n = todo.pop()
        if n in texts:
            continue
        if n in local:
            raw = (HERE / path_of(n)).read_bytes()
            imports, body = api["header"](api["code"](n, raw.decode()))
            require(not api["BANNED"].search(body), f"unapproved command in {n}")
            require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
            prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
            expected = [k for k, (m, _) in targets.items() if n == m]
            require(prints == expected, f"incorrect declarations in {n}")
        else:
            require(n in UPSTREAM, f"unexpected import {n}")
            raw = checked(GOT / path_of(n), UPSTREAM[n])
            imports, _ = api["header"](re.sub(r"/-.*?-/|--[^\n]*", " ", raw.decode(), flags=re.S))
        texts[n] = raw
        deps[n] = [k for k in imports if k.split(".")[0] not in api["EXTERNAL"]]
        todo.extend(deps[n])
    require(set(texts) == local | set(UPSTREAM), "unreachable file")
    require(deps["StressClaim"] == ["GoT.Defs"], "claim dependencies")
    require(deps["OneClaim"] == ["StressClaim"], "plateau dependencies")
    compare_fields(texts)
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
          "def theoremName := " + tick + "LocalStress.stress_from_one")
    patch("def statement := " + tick + "GoT.Stmt.Root",
          "def statement := " + tick + "LocalStress.PlateauClaim")
    patch("def goal := " + tick + "GoT.GapOfTheory\n", "")
    patch("def statementModules := [" + tick + "GoT.Defs, " + tick + "GoT.Stmt.Root]",
          "def statementModules := [" + tick + "GoT.Defs, " + tick + "StressClaim, " + tick + "OneClaim]")
    patch('  unless root.levelParams.isEmpty && root.value? == some (mkConst goal) do refuse s!"{statement} is not {goal}"',
          '  unless root.levelParams.isEmpty && root.isDefinition && root.type == mkSort .zero do refuse "expected Prop"')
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
                                   apart, {**env, "LEAN_PATH": os.pathsep.join(map(str, [apart, *libs]))})
            require(code == 0, f"statement file {name} {out[-3000:]}")
            checked(apart / src.with_suffix(".olean"), digest((stage / src.with_suffix(".olean")).read_bytes()))
        print("Independent statement recompilation matches.", flush=True)
        (fresh / "Replay.lean").write_bytes(program)
        (fresh / "modules.txt").write_text("".join(name + "\n" for name in texts))
        code, out = api["run"]([lean, "--run", "Replay.lean", stage, apart, "modules.txt",
                                lean.parents[1] / "lib/lean", *libs], fresh, {**env, "LEAN_ABORT_ON_PANIC": "1"})
        print(out)
        require(code == 0 and "replay: the kernel accepts LocalStress.stress_from_one : "
                "LocalStress.PlateauClaim; axioms " in out, "replay")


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
    print("PASS. The independent statement retains the one-witness hypotheses.")


if __name__ == "__main__":
    main()
