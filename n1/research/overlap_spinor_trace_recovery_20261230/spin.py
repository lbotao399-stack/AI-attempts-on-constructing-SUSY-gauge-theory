"""Check both current divergences, the stress traces and symmetry from spinor traces."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_current_conservation_20261230"
SCRIPT = "8a2ba47c11a559cae520cb0bbc87ea6fcc64bbe8c8147a23baf150ba156f6a9d"
PINS = "2e9b27ebf333f0e37d6eec4951c329b8b6f3df59d50b81594f0d132f64898c99"
LIST = "7aab24b7331de8f1f29fc323ea1481c668b10859731dc2905de413d7e128a1c3"
CLAIMS = {
    "SpinClaim": "676c969fbebc7874b77deec3159a1bf7fab16b972631abac8eabefc5818d87fa",
    "TraceClaim": "fef5805af91929779232e96d80f0bbec02dabecae041b3a42c4f6bef5b4b4b24",
    "ConservedClaim": "2ec38dd19a62b3ddd849a8965b9cc22f8f8c5c5c82ae22601c39bb1e608b5c21",
    "TraceSharp": "c31492b34c7dc5b0200929af3de471d544cb3353b3418050a640ae144e378aec",
}
RESULTS = {
    "TraceBalance.derive": "TraceBalance.Consequences",
    "TraceBalance.conserved": "TraceBalance.Conserved",
    "TraceBalance.restore": "TraceBalance.Reduced",
    "TraceBalance.gap": "TraceBalance.Gap",
    "TraceBalance.sharp": "TraceBalance.ReducedSharp",
}


def compare_fields(texts, require):
    """The new input structures use the original field types unchanged."""
    def fields(name, mod, stop):
        s = texts[mod].decode().split(f"structure {name} (T : Theory) : Prop where\n")[1]
        body = re.sub(r"/-.*?-/", "", s.split(stop)[0], flags=re.S)
        rows = [part.strip() for part in re.split(r"\n(?=  \S)", body) if part.strip()]
        types = {r.split()[0]: " ".join(r.split()) for r in rows}
        require(len(types) == len(rows), "repeated field")
        return types

    original = fields("SYM", "GoT.Defs", "def MassGap")
    seed = fields("Seed", "StressClaim", "def Ward")
    spin = fields("SpinData", "SpinClaim", "def Consequences")
    core = fields("Core", "TraceClaim", "structure Outer")
    outer = fields("Outer", "TraceClaim", "def Reduced")
    removed = {"J_dim", "Θ_dim", "Θ_conserved", "stress_charge", "trace", "trace_mirror", "Θ_symm"}
    require((len(seed), len(core), len(outer), len(spin)) == (15, 9, 28, 3), "field counts")
    require(seed | core | outer == {k: v for k, v in original.items() if k not in removed},
            "the 52 retained fields")
    require(spin == {k: original[k] for k in ("charge_anti", "J_trace", "Jb_trace")},
            "the spin input")
    before = texts["BalanceSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    after = texts["TraceSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    require(after == before.replace("Data T → Additional T", "Core T → Outer T") and after != before,
            "sharp conclusion")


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
        require(re.fullmatch("[A-Za-z][A-Za-z0-9]*", m) and kind in {"def", "theorem", "structure"}, r)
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
    prefix = "  let wanted : List (Name × Name × Nat) := ["
    kinds = {"theorem": 0, "def": 1, "structure": 2}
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
    script = PREVIOUS / "balance.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed conservation verifier")
    base = runpy.run_path(str(script))["prepare"]()
    out = extend(base, HERE, "TraceEnd", "BalanceEnd", "TraceBalance", LIST, CLAIMS, RESULTS, (35, 86))
    compare_fields(out[2], out[0]["require"])
    return out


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
    print("PASS. Fourteen statement modules rebuilt apart. Conditional on the retained fields and OneWard.")


if __name__ == "__main__":
    main()
