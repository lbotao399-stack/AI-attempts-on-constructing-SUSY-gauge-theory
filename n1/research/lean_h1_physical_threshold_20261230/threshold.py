"""Verify the sharp physical threshold on the pinned H1 + theory source closure."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GOT = HERE.parent / "gap_of_theory_20261227"
READ = HERE.parent / "lean_h1_euclidean_gap_20261230"
LOCK = HERE.parent / "mass_gap_h1_native_point_transfer_20261228" / "sources.json"
UPSTREAM = "982da95d021dd4829afa1a51435d9a7efe930175fb065b69a640c714e9637117"
CLAIM = "c9594e94a0933903386b098f6ba11b31c3a6fd7e97bf44d3261f33c2de726266"
SCRIPT = "baf611be02df7abc741f77d559e564ea53e1c25e670203dd1139ef1b67b7ca02"
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
ENTRY = "TheoryConclusion"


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
    """Lock the exact transitive inputs, independent of unrelated additions to the shared index."""
    pins = json.loads(LOCK.read_bytes())
    rows = (HERE / "declarations.tsv").read_text().splitlines()
    require(rows.pop(0) == "module\tkind\tdeclaration", "declaration header")
    targets = {}
    for row in rows:
        m, kind, n = row.split("\t")
        require(re.fullmatch("Theory[A-Za-z]+", m) and kind in {"theorem", "def"}, row)
        require(re.fullmatch(r"GoT\.Physical\.[a-zA-Z_]+", n) and n not in targets, row)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {s.stem for s in HERE.glob("*.lean")}, "unexpected proof file")
    require(len(local) == 22 and len(targets) == 45, "incomplete theorem list")
    deps, texts, upstream, todo = {}, {}, {}, [ENTRY]
    while todo:
        n = todo.pop()
        if n in texts:
            continue
        require(re.fullmatch(r"[a-zA-Z0-9_]+(?:\.[a-zA-Z0-9_]+)*", n), n)
        if n in local:
            raw = (HERE / path_of(n)).read_bytes()
            imports, body = api["header"](api["code"](n, raw.decode()))
            require(not api["BANNED"].search(body), f"unapproved command in {n}")
            require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
            prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
            expected = [k for k, (m, _) in targets.items() if n == m]
            require(prints == expected, f"incorrect declarations in {n}")
        else:
            if n.split(".")[0] in api["OURS"]:
                raw = (GOT / path_of(n)).read_bytes()
                if n not in api["PINNED_HERE"]:
                    api["scan"](n, raw.decode())
            elif n in pins:
                path = (ROOT / pins[n]["path"]).resolve()
                require(ROOT in path.parents, n)
                raw = checked(path, pins[n]["sha256"])
            else:
                raw = (READ / path_of(n)).read_bytes()
            upstream[n] = digest(raw)
            imports, _ = api["header"](re.sub(r"/-.*?-/|--[^\n]*", " ", raw.decode(), flags=re.S))
        texts[n] = raw
        deps[n] = [k for k in imports if k.split(".")[0] not in api["EXTERNAL"]]
        todo.extend(deps[n])
    lock = "".join(n + " " + upstream[n] + "\n" for n in sorted(upstream))
    require(len(upstream) == 2133 and digest(lock.encode()) == UPSTREAM, "transitive dependency drift")
    require(set(texts) == local | set(upstream), "unreachable file")
    for m, sha in api["STATEMENT"].items():
        require(digest(texts[m]) == sha, f"statement {m}")
    return texts, deps, targets


def client(api, targets):
    """Extend the original kernel client in memory. Keep the old theorem and all its checks."""
    program = checked(GOT / "Replay.lean", api["REPLAY_SHA"]).decode()

    def patch(old, new):
        nonlocal program
        require(program.count(old) == 1, old)
        program = program.replace(old, new)

    tick = chr(96)
    patch("def entry := " + tick + "GapOfTheory", "def entry := " + tick + ENTRY)
    patch("def statementModules := [", "def statementModules := [" + tick + "TheoryClaim, ")
    patch("closure s.info [statement]", "closure s.info [" + tick + "GoT.Physical.Sharp, statement]")
    rows = ",\n    ".join(f"({tick}{n}, {tick}{m}, {str(k == 'theorem').lower()})"
                         for n, (m, k) in targets.items())
    checks = """  let wanted : List (Name × Name × Bool) := [
    """ + rows + """]
  for (n, m, isThm) in wanted do
    let some d := s.info[n]? | refuse s!"missing {n}"
    unless s.origin[n]? == some m do refuse s!"owner of {n}"
    unless (if isThm then d.isTheorem else d.isDefinition) do refuse s!"kind of {n}"
  let some result := s.info[TICKGoT.Physical.sharp]? | refuse "missing conclusion"
  unless result.levelParams.isEmpty && result.type == mkConst TICKGoT.Physical.Sharp do
    refuse "wrong sharp statement"
  let all ← closure s.info (theoremName :: (wanted.map Prod.fst ++ literals))"""
    patch("  let all ← closure s.info (theoremName :: literals)", checks.replace("TICK", tick))
    patch("  return 0\n", '  IO.println s!"additional kernel checks: {wanted.length} declarations, including GoT.Physical.sharp : GoT.Physical.Sharp"\n  return 0\n')
    return program.encode()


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
    # A fresh runpy namespace. Only our independent statement is added to
    # the verifier's list of files to recompile in a separate environment.
    api["STATEMENT"]["TheoryClaim"] = CLAIM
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
        api["replay"](lean, libs, stage, texts, driver)
    print("PASS. This implication retains SYM T as a hypothesis.")


if __name__ == "__main__":
    main()
