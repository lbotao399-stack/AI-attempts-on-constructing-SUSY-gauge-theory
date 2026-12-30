"""Verify sharp Euclidean decay and arbitrarily slow normalized tails on smooth vectors."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import re
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "lean_h1_energy_realization_20261230"
SCRIPT = "4afa1946edb99874df45394accac67dac2a55800ece2b985c99efa8494fa561b"
PINS = "bed0d8f277d123c1d8a672d4abf90be8203bdfe73b92c098b76071bbcd5abb81"
LIST = "a9640c3ecc4a893228f0b3a56e439e26f6c043cd85e31ec30077192266c80fc3"
CLAIMS = {
    "RimClaim": "8b4cda157c50ca4fb6a4b713c15ff778ac6e85aba101920bd2e427eaca7259ca",
    "RimHeat": "d0cd40b6c90c330e5ca57fca6e165de13c1539a6818384459615e29f72fb0a81",
}
RESULTS = {
    "GoT.SlowEdge.normalized": "GoT.SlowEdge.HeatReading",
    "GoT.SlowEdge.fading": "GoT.SlowEdge.Fading",
    "GoT.SlowEdge.obstruction": "GoT.SlowEdge.Obstruction",
    "GoT.SlowEdge.full": "GoT.SlowEdge.Exact",
}


# Specialization of the spin verifier to the original H1 boolean declaration table.
def extend(base, path, entry, parent, space, table, claims, results, count):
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
        require(re.fullmatch("[A-Za-z][A-Za-z0-9]*", m) and kind in {"def", "theorem"}, r)
        require(re.fullmatch(re.escape(space) + r"\.[\w.]+", n) and n not in targets, r)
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
    for n, h in claims.items():
        require(prev["digest"](texts[n]) == h, n)
        api["STATEMENT"][n] = h

    s = client.decode()
    tick = chr(96)

    def patch(old, new):
        nonlocal s
        require(s.count(old) == 1, old)
        s = s.replace(old, new)

    patch("def entry := " + tick + parent, "def entry := " + tick + entry)
    prefix = "def statementModules := ["
    patch(prefix, prefix + ", ".join(tick + n for n in claims) + ", ")
    prefix = "closure s.info ["
    patch(prefix, prefix + ", ".join(tick + n for n in results.values()) + ", ")
    prefix = "  let wanted : List (Name × Name × Bool) := ["
    kinds = {"theorem": "true", "def": "false"}
    patch(prefix, prefix + "".join(f"\n    ({tick}{n}, {tick}{m}, {kinds[k]}),"
                                  for n, (m, k) in targets.items()))
    checks = ""
    for name, tp in results.items():
        checks += f"""  let some th := s.info[{tick}{name}]? | refuse "missing {name}"
  unless th.levelParams.isEmpty && th.type == mkConst {tick}{tp} do refuse "wrong type of {name}"
"""
    patch("  let some result := ", checks + "  let some result := ")
    program = s.encode()
    print(f"combined closure {len(texts)}, {len(targets)} new declarations, "
          f"kernel client {prev['digest'](program)}", flush=True)
    return prev, api, texts, deps, program


def prepare():
    script = PREVIOUS / "realize.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "RimEnd", "RealEnd", "GoT.SlowEdge", LIST, CLAIMS, RESULTS, (17, 38))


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
    print("PASS. 10 statement modules rebuilt apart. The tail is a consequence of SYM. The measure construction does not assume a physical model.")


if __name__ == "__main__":
    main()
