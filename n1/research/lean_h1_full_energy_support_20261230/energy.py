"""Replay the common energy null sets and the smooth Weyl spectrum above the vacuum."""
import argparse
import json
from pathlib import Path
import re
import runpy
import tempfile
from hashlib import sha256

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "lean_h1_physical_threshold_20261230" / "threshold.py"
PREVIOUS_SHA = "f13fb5005261feb52d48697c6ac068dfaa2e894cb6bb3214f5950d852fa730af"
MORE = "0278ab2efd585b623f7ac5bb5be0ab26c1f5054c2bd9057cd480ada7c5f34d42"
LIST = "8fcca729f54eb64edcbb3104bf608e1317705799d5c5e4da25f368b8b34b5d51"
CLAIMS = {
    "EnergyClaim": "e7c390faa3986bacbedb8f36aa7455f1fda2c689eae598b2fa040f1e19b40898",
    "EnergyExact": "ccbd8dbe8c9107149348a844ee0e95faadbbe93ba3a8807419aa43bf420a0e6b",
}


def sources(prev, api):
    """Reuse the exact previous source closure and check every additional dependency."""
    check, require = prev["checked"], prev["require"]
    api["STATEMENT"]["TheoryClaim"] = prev["CLAIM"]
    texts, deps, old = prev["sources"](api)
    require(len(texts) == 2155 and len(old) == 45, "previous closure")
    extra = json.loads(check(HERE / "more.json", MORE))
    rows = check(HERE / "declarations.tsv", LIST).decode().splitlines()[1:]
    targets = {}
    for r in rows:
        m, kind, n = r.split("\t")
        require(re.fullmatch(r"Energy[A-Za-z]+", m) and kind in {"def", "theorem"}, r)
        require(re.fullmatch(r"GoT\.Energy\.[a-zA-Z_]+", n) and n not in targets, r)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {f.stem for f in HERE.glob("*.lean")}, "source set")
    require(len(local) == 19 and len(targets) == 30 and local.isdisjoint(extra), "new roots")
    names = local | set(extra)
    require(names.isdisjoint(texts), "shadowed import")
    for n in sorted(names):
        path = prev["path_of"](n)
        if n in extra:
            data = check(prev["READ"] / path, extra[n])
            imports, _ = api["header"](re.sub(r"/-.*?-/|--[^\n]*", " ", data.decode(), flags=re.S))
        else:
            data = (HERE / path).read_bytes()
            imports, body = api["header"](api["code"](n, data.decode()))
            require(not api["BANNED"].search(body), n)
            require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
            prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
            require(prints == [k for k, (m, _) in targets.items() if m == n], n)
        texts[n] = data
        deps[n] = [m for m in imports if m.split(".")[0] not in api["EXTERNAL"]]
    reachable, todo = set(), ["EnergyConclusion"]
    while todo:
        m = todo.pop()
        if m not in reachable:
            reachable.add(m)
            todo.extend(deps[m])
    require(reachable == texts.keys() and len(texts) == 2178, "full import closure")
    for n, h in CLAIMS.items():
        require(prev["digest"](texts[n]) == h, n)
        api["STATEMENT"][n] = h
    return texts, deps, old | targets


def client(prev, api, wanted):
    """Retain the previous checks and require a second theorem of the exact specified type."""
    s = prev["client"](api, wanted).decode()

    def patch(old, new):
        nonlocal s
        prev["require"](s.count(old) == 1, old)
        s = s.replace(old, new)

    mark = chr(96)
    patch("def entry := " + mark + "TheoryConclusion", "def entry := " + mark + "EnergyConclusion")
    patch("def statementModules := [",
          f"def statementModules := [{mark}EnergyClaim, {mark}EnergyExact, ")
    patch("closure s.info [" + mark + "GoT.Physical.Sharp, statement]",
          f"closure s.info [{mark}GoT.Energy.Exact, {mark}GoT.Physical.Sharp, statement]")
    patch("  let some result := ", f"""  let some energy := s.info[{mark}GoT.Energy.full]? | refuse "missing energy result"
  unless energy.levelParams.isEmpty && energy.type == mkConst {mark}GoT.Energy.Exact do
    refuse "wrong energy statement"
  let some result := """)
    patch("including GoT.Physical.sharp : GoT.Physical.Sharp",
          "including GoT.Physical.sharp : GoT.Physical.Sharp and GoT.Energy.full : GoT.Energy.Exact")
    return s.encode()


def prepare():
    if sha256(PREVIOUS.read_bytes()).hexdigest() != PREVIOUS_SHA:
        raise ValueError("changed threshold verifier")
    prev = runpy.run_path(str(PREVIOUS))
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        sha, name = row.split("  ")
        prev["require"](Path(name).name == name, name)
        prev["checked"](HERE / name, sha)
    script = prev["GOT"] / "verify.py"
    prev["checked"](script, prev["SCRIPT"])
    api = runpy.run_path(str(script))
    prev["checked"](api["PROJECT"] / "lake-manifest.json", prev["MANIFEST"])
    texts, deps, targets = sources(prev, api)
    driver = client(prev, api, targets)
    print(f"source closure {len(texts)}, declarations {len(targets)}, kernel client {prev['digest'](driver)}",
          flush=True)
    return prev, api, texts, deps, driver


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
        api["replay"](lean, libs, stage, texts, driver)
    print("PASS. Five statement files rebuilt apart. The implication assumes SYM T.")


if __name__ == "__main__":
    main()
