"""Verify vacuum purity, invariant values and chiral moments."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_sector_operators_20261230"
SCRIPT = "88de31b5a0363045be0d084136c308c40976a37fd1fee936f9bd73fd48b3471b"
PINS = "7f000151d9147741821443df4cd3ec381f5ec2e84819cd9cc7b13a199b5008f2"
LIST = "db89ed0f4721ca08adc5720277c7af8685e5969f87d2400f878375443095f1d3"
SPACES = {
    "PuBase": "SectorPurity",
    "PuBlend": "SectorPurity",
    "PuClaim": "SectorPurity",
    "PuCluster": "SectorPurity",
    "PuDecompose": "SectorPurity",
    "PuEnd": "SectorPurity",
    "PuEscape": "SectorPurity",
    "PuNormalize": "SectorPurity",
    "PuOpen": "SectorPurity",
    "PuParts": "SectorPurity",
    "PuPolar": "SectorPurity",
    "PuReverse": "SectorPurity",
    "PuSquare": "SectorPurity",
    "PuUnique": "SectorPurity",
    "VaAlgebra": "SectorValue",
    "VaCharacter": "SectorValue",
    "VaClaim": "SectorValue",
    "VaCompress": "SectorValue",
    "VaDerivative": "SectorValue",
    "VaDimension": "SectorValue",
    "VaEnd": "SectorValue",
    "VaEnergy": "SectorValue",
    "VaIntegral": "SectorValue",
    "VaInvariant": "SectorValue",
    "VaJacobian": "SectorValue",
    "VaLorentz": "SectorValue",
    "VaMotion": "SectorValue",
    "VaNormalize": "SectorValue",
    "VaPoly": "SectorValue",
    "VaRealForm": "SectorValue",
    "VaRules": "SectorValue",
    "VaTarget": "SectorValue",
    "VaUnique": "SectorValue",
    "VaUnit": "SectorValue",
    "VaVariations": "SectorValue",
    "ChVAe": "ChiralValues",
    "ChVBorel": "ChiralValues",
    "ChVClaim": "ChiralValues",
    "ChVCollisions": "ChiralValues",
    "ChVCoordinates": "ChiralValues",
    "ChVDense": "ChiralValues",
    "ChVDisintegration": "ChiralValues",
    "ChVEnd": "ChiralValues",
    "ChVFibers": "ChiralValues",
    "ChVHeat": "ChiralValues",
    "ChVMoment": "ChiralValues",
    "ChVOrdered": "ChiralValues",
    "ChVPieces": "ChiralValues",
    "ChVPoints": "ChiralValues",
    "ChVProjection": "ChiralValues",
    "ChVRead": "ChiralValues",
    "ChVReal": "ChiralValues",
    "ChVReconstruction": "ChiralValues",
    "ChVSchwartz": "ChiralValues",
    "ChVShift": "ChiralValues",
    "ChVSign": "ChiralValues",
    "ChVSpectral": "ChiralValues",
    "ChVStep": "ChiralValues",
    "ChVSymbols": "ChiralValues",
    "ChVTarget": "ChiralValues",
    "ChVTerm": "ChiralValues",
    "ChVTrace": "ChiralValues",
    "LoContinuity": "LorentzGerm",
    "LoFlat": "LorentzGerm",
    "LoFlow": "LorentzGerm",
    "LoGEnd": "LorentzGerm",
    "LoGermClaim": "LorentzGerm",
    "LoHeat": "LorentzGerm",
    "LoImaginary": "LorentzGerm",
    "LoPatch": "LorentzGerm",
    "LoPeak": "LorentzGerm",
    "LoShift": "LorentzGerm",
    "LoVertical": "LorentzGerm",
    "LoAverage": "LorentzFirst",
    "LoDifferential": "LorentzFirst",
    "LoFirstClaim": "LorentzFirst",
    "LoFirstEnd": "LorentzFirst",
    "LoIncrement": "LorentzFirst",
    "LoOrbit": "LorentzFirst",
    "LoPrimitive": "LorentzFirst",
    "LoReal": "LorentzFirst",
    "LoSliding": "LorentzFirst",
    "LoTestDerivative": "LorentzFirst",
    "LoWeakClaim": "LorentzFirst",
    "LoWindow": "LorentzFirst",
    "LoAllBoosts": "LorentzReflect",
    "LoOffset": "LorentzReflect",
    "LoRadii": "LorentzReflect",
    "LoRealOrbit": "LorentzReflect",
    "LoRealUniqueness": "LorentzReflect",
    "LoReflectClaim": "LorentzReflect",
    "LoReflectEnd": "LorentzReflect",
    "LoTestSpan": "LorentzReflect",
    "LoTurnDerivative": "LorentzReflect",
    "PvClaim": "PureMoments",
    "PvEnd": "PureMoments",
    "PvList": "PureMoments",
    "PvRead": "PureMoments"
}
CLAIMS = {
    "GoT.Compat": "74ce41a524e5f6137c6ebd1e91eb06ecf84cbd087fb05174d6850076a076e4a8",
    "GoT.Lib.Terms": "882d15f8607d503ce433e3a92f34c745c6742497730a8482e1d4fed2b2c566d5",
    "GoT.Lib.Spectral": "53e2084a57f9b262408623b7ae6d04f5eac0455a9c51b3d326238328c8f44510",
    "PuClaim": "63a3a5386ffdc205087e3deda1ab5ebbf9fe549bfb3f499770b37bd79f897234",
    "VaClaim": "ff69634dbdbbd30b28cf52bd3c136f733ed2c15daea9a6733556af1e2a749e09",
    "VaRules": "1d64d8a169d1001902fc6a572e8070fc5fe500d5fc0070a6fe8a118fe06a8a17",
    "VaTarget": "ef118c8642f83b9c11f39b71abd799fc79f2d2ca7d912137c15c62e3e634d756",
    "ChVClaim": "99bfb77420cb6467c34a51ae111017a538ef5127aac67b5e981ad3f13f6fd0cc",
    "ChVSymbols": "b94be5d9537b63bb546dcf92715ec6b6bd97ffe46410353063610d03f034c191",
    "ChVPoints": "5567e4dfe4f1dbbdfc8a12312bc4bebbc3ba691aaaf0cc4ca42c3dd17b9d7bf9",
    "ChVFibers": "8f5372e585523c78f515aff60b9b9ec3cc68b3e464f01f57d608ba4111f7fb10",
    "ChVTarget": "49b9c09d2825140f97b9a150ad3508b77da5a85eabd0de404ecb89eb415e5d77",
    "LoGermClaim": "e400c650bf8f060e672952fd27200707b70d71a89642ca7100f9fe75ef5359a4",
    "LoFirstClaim": "b4d3a35ee821fd0b14d638fae619b11aff76abc7378fd5d0ddae73d2ff967b39",
    "LoWeakClaim": "d2dd118e66b902a9dfd8b75175e0668919512660142917c5133cbf26f0d75c2e",
    "LoReflectClaim": "9dae43016f0d147b6c29eb590a47366883aefb6abdf814a829af7759772642dc",
    "PvClaim": "bc588159faf2d290a2ed070066182fdb0ace306dc839864bf0a3980d741e3feb"
}
RESULTS = {
    "SectorPurity.convex": "SectorPurity.ConvexClaim",
    "SectorPurity.irreducible": "SectorPurity.IrreducibleClaim",
    "SectorPurity.purity": "SectorPurity.PurityClaim",
    "SectorValue.on_fixed": "SectorValue.BoundClaim",
    "SectorValue.values_unique": "SectorValue.UniqueClaim",
    "SectorValue.norm_control": "SectorValue.NormClaim",
    "SectorValue.algebra": "SectorValue.AlgebraClaim",
    "SectorValue.dimension": "SectorValue.DimensionClaim",
    "SectorValue.derivative": "SectorValue.DerivativeClaim",
    "SectorValue.variation": "SectorValue.VariationClaim",
    "SectorValue.rotation": "SectorValue.RotationClaim",
    "SectorValue.values": "SectorValue.Target",
    "ChiralValues.schwartz": "ChiralValues.SchwartzClaim",
    "ChiralValues.projection": "ChiralValues.ProjectionClaim",
    "ChiralValues.realtime": "ChiralValues.RealClaim",
    "ChiralValues.homogeneous": "ChiralValues.HomogeneousClaim",
    "ChiralValues.symbols": "ChiralValues.SymbolClaim",
    "ChiralValues.spectral": "ChiralValues.SpectralClaim",
    "ChiralValues.heat_semigroup": "ChiralValues.HeatClaim",
    "ChiralValues.ordered_product": "ChiralValues.OrderedClaim",
    "ChiralValues.points": "ChiralValues.PointClaim",
    "ChiralValues.fibers": "ChiralValues.FiberClaim",
    "ChiralValues.spin": "ChiralValues.SpinClaim",
    "ChiralValues.construct": "ChiralValues.Target",
    "LorentzGerm.heat": "LorentzGerm.HeatClaim",
    "LorentzGerm.shift": "LorentzGerm.ShiftClaim",
    "LorentzGerm.disc": "LorentzGerm.DiscClaim",
    "LorentzGerm.word": "LorentzGerm.WordClaim",
    "LorentzGerm.group": "LorentzGerm.GroupClaim",
    "LorentzFirst.extension": "LorentzFirst.ExtensionClaim",
    "LorentzFirst.real_group": "LorentzFirst.RealGroup",
    "LorentzFirst.weak_extension": "LorentzFirst.WeakExtension",
    "LorentzFirst.weak_group": "LorentzFirst.WeakGroup",
    "LorentzReflect.pairings": "LorentzReflect.PairingsClaim",
    "LorentzReflect.extension": "LorentzReflect.ReflectExtension",
    "LorentzReflect.group": "LorentzReflect.ReflectGroup",
    "PureMoments.factor": "PureMoments.FactorClaim",
    "PureMoments.reflected": "PureMoments.ReflectedClaim"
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
        require(re.fullmatch("[A-Za-z][A-Za-z0-9]*", m) and kind in {"def", "theorem", "structure"}, r)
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
    script = PREVIOUS / "operators.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "PvEnd", "DmLaw", SPACES, LIST, CLAIMS, RESULTS, (98, 291))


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
    print("PASS. Rebuilt 72 statement and support modules apart. The sector results require the stated continuum inputs.")


if __name__ == "__main__":
    main()
