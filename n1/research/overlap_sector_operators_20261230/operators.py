"""Verify the mixed sector operator theorems and the dominated state law."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_invariant_closure_20261230"
SCRIPT = "6f5a4db5b5a90431c53014d7a7f14535fd1633724ed7c01ee641bbe133b3643e"
PINS = "90147619cc00e2adc72e3123a8a52fc9fe8f4011a8f0b0bf92aac7844598a8d7"
LIST = "a4833f19429b5d5651700c7587bbfd24f8ae469697407fd0694ca75312bc9ef6"
SPACES = {
    "Sz": "SectorLimit",
    "Ql": "ChargeLift",
    "Lo": "LorentzCorner",
    "Dm": "DominatedState"
}
CLAIMS = {
    "SzClaim": "8269a15f331e399769c48269c74a6ede962a39709b69ead005979613a18fe618",
    "SzStrongClaim": "80f7997114bf2b345008c507d09ba71b450432b89a1111a0532646bdb20788b7",
    "LoClaim": "9fbd283f15be59dc42a33e2df5b01d5507de3f0e5dec50d6ea3c901955b5d3eb",
    "QlData": "b37c2df3051b5214856000a04752b9db101b79d2231c53cb09a5b430aa7d18fc",
    "QlDomain": "d44cd6aa84071f80534bfe9d0ea0d68c0d0197eeb81a5059b3c16c7d4982a48b",
    "QlCriterion": "f40812aa53537aae7b5ad70814afaa71b13c9b3fa4caf44465100f928604aedc",
    "QlRealData": "4a337298f4f50a3ada3e0dd453284d2aa172e8816db77590703fd9d6e6a6e8e2",
    "DmClaim": "7a33a4f816d23b07af8e7756570ea7400f1828ae79404862c0e26a28241d7bca",
    "DmState": "f9af104f41a428f0109e377114ee4a88082c5ab3e353d7d38bd26744736d84aa"
}
RESULTS = {
    "SectorLimit.orbit_bound": "SectorLimit.OrbitBound",
    "SectorLimit.spatial": "SectorLimit.SpatialLimit",
    "SectorLimit.spacelike": "SectorLimit.SpacelikeLimit",
    "SectorLimit.detect": "SectorLimit.Detect",
    "SectorLimit.variance": "SectorLimit.Variance",
    "SectorLimit.strong_criterion": "SectorLimit.StrongCriterion",
    "LorentzCorner.turn": "LorentzCorner.TurnClaim",
    "LorentzCorner.invariance": "LorentzCorner.InvarianceClaim",
    "LorentzCorner.symmetry": "LorentzCorner.SymmetryClaim",
    "LorentzCorner.criterion": "LorentzCorner.Criterion",
    "LorentzCorner.lift": "LorentzCorner.LiftClaim",
    "ChargeLift.kills": "ChargeLift.KillsFixed",
    "ChargeLift.smooth": "ChargeLift.SmoothClaim",
    "ChargeLift.domains": "ChargeLift.DomainClaim",
    "ChargeLift.closed": "ChargeLift.ClosedClaim",
    "ChargeLift.lift": "ChargeLift.LiftClaim",
    "ChargeLift.test": "ChargeLift.TestClaim",
    "ChargeLift.cores": "ChargeLift.CoreClaim",
    "ChargeLift.real": "ChargeLift.RealClaim",
    "ChargeLift.kernel": "ChargeLift.KernelClaim",
    "DominatedState.representation": "DominatedState.Representation",
    "DominatedState.diagonal": "DominatedState.Diagonal",
    "DominatedState.law": "DominatedState.StateLaw"
}


# Adapted from the spinor trace verifier to check four branches in a single import.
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
        require(re.fullmatch("[A-Za-z][A-Za-z0-9]*", m) and kind in {"def", "theorem", "structure"}, r)
        require(re.fullmatch(re.escape(spaces[m[:2]]) + r"\.[\w.]+", n) and n not in targets, r)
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


def prepare():
    script = PREVIOUS / "closure.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "DmLaw", "WtEnd", SPACES, LIST, CLAIMS, RESULTS, (78, 207))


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
    print("PASS. 55 statement modules rebuilt apart. The sector results require the stated continuum inputs.")


if __name__ == "__main__":
    main()
