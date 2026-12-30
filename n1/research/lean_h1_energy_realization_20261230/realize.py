"""Recover exactly all vector energy laws on the original Hilbert space."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "lean_h1_full_energy_support_20261230" / "energy.py"
PREVIOUS_SHA = "54d9e7168ec57c24268749dd802e2dc4d0a8412934ae7f848adf36e308b07d69"
PINS = "98c7fedf933f2c5e2017e21395810c5f154a31f5074c9650fcf814de2c1a3b76"
LIST = "4c8c885c16c65a287c7d8f26683dcdf73b62621722a43fe9deb7d19dc37ccc9d"
CLAIMS = {
    "RealClaim": "5ab86327aa538ba161a0e425f283fd2b074cb8c8ff2bf74792f2c45b5b1f23ef",
    "RealSmoothClaim": "e63bc2329ba7eeb8aa5061d5e6a5915234f3a9011387d02562f0ecf398d53dd6",
    "RealExact": "f56f5be2f5ae419ff29be2b963d3336c6e9746e8c3f5889fbfd2cab10e80b11e",
}
RESULTS = {
    "attainable": "Attainable",
    "smooth": "Smooth",
    "smooth_law": "SmoothLaw",
    "faithful": "Faithful",
    "full": "Exact",
}


def sources(es, prev, api, texts, deps):
    """Check the additional import graph against the inherited source closure."""
    check, require = prev["checked"], prev["require"]
    old = {}
    for folder in (prev["HERE"], es["HERE"]):
        for row in (folder / "declarations.tsv").read_text().splitlines()[1:]:
            m, kind, name = row.split("\t")
            old[name] = (m, kind)
    require(len(texts) == 2178 and len(old) == 75, "previous closure")
    rows = check(HERE / "declarations.tsv", LIST).decode().splitlines()[1:]
    targets = {}
    for r in rows:
        m, kind, n = r.split("\t")
        require(re.fullmatch(r"Real[A-Za-z]+", m) and kind in {"def", "theorem"}, r)
        require(re.fullmatch(r"GoT\.Realization\.[a-zA-Z_]+", n) and n not in targets, r)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {f.stem for f in HERE.glob("*.lean")}, "source set")
    require(len(local) == 26 and len(targets) == 55, "new roots")
    require(local.isdisjoint(texts) and targets.keys().isdisjoint(old), "shadowed name")
    for n in sorted(local):
        data = (HERE / prev["path_of"](n)).read_bytes()
        imports, body = api["header"](api["code"](n, data.decode()))
        require(not api["BANNED"].search(body), n)
        require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
        prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
        require(prints == [k for k, (m, _) in targets.items() if m == n], n)
        texts[n] = data
        deps[n] = [m for m in imports if m.split(".")[0] not in api["EXTERNAL"]]
    reachable, todo = set(), ["RealEnd"]
    while todo:
        m = todo.pop()
        if m not in reachable:
            reachable.add(m)
            todo.extend(deps[m])
    require(reachable == texts.keys() and len(texts) == 2204, "full import closure")
    for n, h in CLAIMS.items():
        require(prev["digest"](texts[n]) == h, n)
        api["STATEMENT"][n] = h
    return texts, deps, old | targets


def client(es, prev, api, wanted):
    """Retain the previous checks and require each new conclusion of the exact specified type."""
    s = es["client"](prev, api, wanted).decode()

    def patch(old, new):
        nonlocal s
        prev["require"](s.count(old) == 1, old)
        s = s.replace(old, new)

    mark = chr(96)
    patch("def entry := " + mark + "EnergyConclusion", "def entry := " + mark + "RealEnd")
    patch("def statementModules := [",
          f"def statementModules := [{mark}RealClaim, {mark}RealSmoothClaim, {mark}RealExact, ")
    patch("closure s.info [" + mark + "GoT.Energy.Exact, ",
          f"closure s.info [{mark}GoT.Realization.Exact, {mark}GoT.Energy.Exact, ")
    checks = ""
    for name, goal in RESULTS.items():
        checks += f"""  let some wit := s.info[{mark}GoT.Realization.{name}]? | refuse "missing {name}"
  unless wit.levelParams.isEmpty && wit.type == mkConst {mark}GoT.Realization.{goal} do
    refuse "wrong type of {name}"
"""
    patch("  let some energy := ", checks + "  let some energy := ")
    patch("and GoT.Energy.full : GoT.Energy.Exact",
          "and GoT.Energy.full : GoT.Energy.Exact and all five realization conclusions")
    return s.encode()


def prepare():
    if sha256(PREVIOUS.read_bytes()).hexdigest() != PREVIOUS_SHA:
        raise ValueError("changed energy verifier")
    es = runpy.run_path(str(PREVIOUS))
    if sha256((es["HERE"] / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed energy sources")
    prev, api, texts, deps, _ = es["prepare"]()
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        sha, name = row.split("  ")
        prev["require"](Path(name).name == name, name)
        prev["checked"](HERE / name, sha)
    texts, deps, targets = sources(es, prev, api, texts, deps)
    driver = client(es, prev, api, targets)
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
    print("PASS. Eight statement files rebuilt apart. The implication assumes SYM T.")


if __name__ == "__main__":
    main()
