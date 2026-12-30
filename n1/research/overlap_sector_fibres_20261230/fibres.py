"""Verify cyclic representations, the integrated Hilbert space and the measurable diagonal algebra."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_sector_spectrum_20261230"
SCRIPT = "0a0bc95619e37d5bfdf9c919f1a877f9cf854ebef0d86a28034b2590c447e64a"
PINS = "49ea8e60194a6e601b8381f18f7b88f82230c4cd4f3f46340b77b60232ec0dde"
LIST = "b0392b38317f51d0a964dc7977e40bdc4d223c6d6a7a3944135ec618008da51a"
SPACES = {
    "SdActs": "StandardSpectrum",
    "SdBounded": "StandardSpectrum",
    "SdClaim": "StandardSpectrum",
    "SdDense": "StandardSpectrum",
    "SdEnd": "StandardSpectrum",
    "SdLaws": "StandardSpectrum",
    "SdMeasure": "StandardSpectrum",
    "SdOntoClaim": "StandardSpectrum",
    "SdPull": "StandardSpectrum",
    "SdRefine": "StandardSpectrum",
    "SdRotate": "StandardSpectrum",
    "SdScalars": "StandardSpectrum",
    "SdSets": "StandardSpectrum",
    "SdSignClaim": "StandardSpectrum",
    "SdSigned": "StandardSpectrum",
    "SdTransfer": "StandardSpectrum",
    "GnClaim": "SectorGNS",
    "GnComplete": "SectorGNS",
    "GnCyclic": "SectorGNS",
    "GnEnd": "SectorGNS",
    "GnFamilyClaim": "SectorGNS",
    "GnGram": "SectorGNS",
    "GnGraph": "SectorGNS",
    "GnGraphClaim": "SectorGNS",
    "GnInsert": "SectorGNS",
    "GnIntegral": "SectorGNS",
    "GnLeft": "SectorGNS",
    "GnLift": "SectorGNS",
    "GnNegative": "SectorGNS",
    "GnNull": "SectorGNS",
    "GnProduct": "SectorGNS",
    "GnSections": "SectorGNS",
    "GnStar": "SectorGNS",
    "GnState": "SectorGNS",
    "GnAll": "SectorIntegral",
    "GnAssemble": "SectorIntegral",
    "GnCommute": "SectorIntegral",
    "GnCompletion": "SectorIntegral",
    "GnGlobalClaim": "SectorIntegral",
    "GnGlobalEnd": "SectorIntegral",
    "GnIntegralCore": "SectorIntegral",
    "GnIsometry": "SectorIntegral",
    "GnLength": "SectorIntegral",
    "GnMultiplier": "SectorIntegral",
    "GnNullAll": "SectorIntegral",
    "GnRead": "SectorIntegral",
    "GnScale": "SectorIntegral",
    "GnTotalClaim": "SectorIntegral",
    "GnTransport": "SectorIntegral",
    "GnUnitary": "SectorIntegral",
    "LiAdditive": "SectorLInfinity",
    "LiBalance": "SectorLInfinity",
    "LiBasic": "SectorLInfinity",
    "LiBoolean": "SectorLInfinity",
    "LiBorel": "SectorLInfinity",
    "LiCalculus": "SectorLInfinity",
    "LiClaim": "SectorLInfinity",
    "LiClopen": "SectorLInfinity",
    "LiComplete": "SectorLInfinity",
    "LiCorner": "SectorLInfinity",
    "LiDensity": "SectorLInfinity",
    "LiDensityClaim": "SectorLInfinity",
    "LiDiagonal": "SectorLInfinity",
    "LiEnd": "SectorLInfinity",
    "LiEvent": "SectorLInfinity",
    "LiHull": "SectorLInfinity",
    "LiInterval": "SectorLInfinity",
    "LiIso": "SectorLInfinity",
    "LiMultiply": "SectorLInfinity",
    "LiNorm": "SectorLInfinity",
    "LiOpsClaim": "SectorLInfinity",
    "LiPartial": "SectorLInfinity",
    "LiPositive": "SectorLInfinity",
    "LiProjection": "SectorLInfinity",
    "LiPvmClaim": "SectorLInfinity",
    "LiScalar": "SectorLInfinity",
    "LiSets": "SectorLInfinity",
    "LiSplit": "SectorLInfinity",
    "LiStrong": "SectorLInfinity",
    "LiTail": "SectorLInfinity",
    "LiTarget": "SectorLInfinity",
    "LiTopology": "SectorLInfinity",
    "LiUniform": "SectorLInfinity",
    "AtClaim": "AtomicSector",
    "AtEnd": "AtomicSector",
    "AtEvent": "AtomicSector",
    "AtUnit": "AtomicSector",
    "SpcClaim": "SectorSeparable",
    "SpcCoordinates": "SectorSeparable",
    "SpcDense": "SectorSeparable",
    "SpcEnd": "SectorSeparable",
    "SpcEnergy": "SectorSeparable",
    "SpcExtend": "SectorSeparable",
    "SpcJets": "SectorSeparable",
    "SpcLabels": "SectorSeparable",
    "SpcOrbit": "SectorSeparable",
    "SpcTail": "SectorSeparable",
    "SpcTests": "SectorSeparable",
    "BcrClaim": "BorelCoordinates",
    "BcrEnd": "BorelCoordinates"
}
CLAIMS = {
    "SdClaim": "e6a572f3f12314979059da944f5a28b5ad2ba31e4f5a4bd279409760a46f0a62",
    "SdSignClaim": "ba1564718a72f0090f102fe1daa633b808bf3d2ef7994cd358b2bdba28680327",
    "SdLaws": "36eb7f2071d110b10157d355952ad805436a018f1a98df8e8e413cd679b1fdc4",
    "SdOntoClaim": "d7c85d59196bf05a85abab86c262a59b32bdc8e7767f8fc0dfc945c32bdc17de",
    "GnClaim": "a82e96c26dd18640b6a7b853ab50e3d30c8a56c3feb1f41709f4f545621d97f0",
    "GnFamilyClaim": "496d1cde7d9f091029a5a770621d206c862f6ec5682ebd8c93eb855b87841cbc",
    "GnGraphClaim": "09d9a9a41f6c82851bea8a5aa9c3b0c7ece95cd6a951bdd270d4213d57da7142",
    "GnGlobalClaim": "2467712818e59065a8096686ac6078bbc148c92e65aa5c2c567e747fb24acf25",
    "GnTotalClaim": "b53b946b5bc8f16d269064ae20edadb445183778de6b33826ac484c25978cd49",
    "LiClaim": "afb19b6798596ca89a88ccff7affc1bbf88f2c518468d35c4de749ed71648b4a",
    "LiSets": "c91dba5b01ec4a12514f5b4d91bebe616879701dee7ee037c54f842ee99bb9ed",
    "LiPvmClaim": "ffa13424636ad3b7ce220bc4ca85b3f76754c9bdecd35725fb0ddd650b7ae915",
    "LiTopology": "a42d741038184765668b129e464e0466dba2a8d7b4e1e301e16aef8ef28ad154",
    "LiOpsClaim": "660987633a6eb834b34c065bd1bbc0a5f4e5678d8495ef135d839281a7c19817",
    "LiDensityClaim": "9a6cd52be9d091249a497582ec06e3fdcb7b7ba724128af0052ec4ff87fbc512",
    "LiTarget": "43533d6667f6a6300d8596d61ea5e9ba6ee2b369ea87634f3238ec2a07090937",
    "AtClaim": "2138ec6bbccbb2bfa274c3ea26be9b9340a07996cda03c2b490e6f1bceca4498",
    "SpcClaim": "4f668f101b4be41619efbc47a97d323e222caccb6a0adca1f9c5472f8c17ead0",
    "BcrClaim": "fb7885ceb2ecaecddb43028bcf83fc7499ee86f1bf731cf76ce811c59d53a4f3"
}
RESULTS = {
    "StandardSpectrum.resolution": "StandardSpectrum.ResolutionClaim",
    "StandardSpectrum.signed_resolution": "StandardSpectrum.SignedResolution",
    "StandardSpectrum.transfer": "StandardSpectrum.TransferClaim",
    "StandardSpectrum.bounded": "StandardSpectrum.BoundedClaim",
    "SectorGNS.states": "SectorGNS.StateClaim",
    "SectorGNS.cyclic": "SectorGNS.CyclicClaim",
    "SectorGNS.closable": "SectorGNS.ClosableClaim",
    "SectorGNS.family": "SectorGNS.FamilyClaim",
    "SectorIntegral.integral_space": "SectorIntegral.GlobalClaim",
    "SectorIntegral.total": "SectorIntegral.TotalClaim",
    "SectorLInfinity.diagonal": "SectorLInfinity.DiagonalClaim",
    "SectorLInfinity.complete": "SectorLInfinity.CompleteClaim",
    "SectorLInfinity.coordinates": "SectorLInfinity.IsometryClaim",
    "SectorLInfinity.positive": "SectorLInfinity.PositiveClaim",
    "SectorLInfinity.indicators": "SectorLInfinity.IndicatorClaim",
    "SectorLInfinity.boolean": "SectorLInfinity.BooleanClaim",
    "SectorLInfinity.additive": "SectorLInfinity.AdditiveClaim",
    "SectorLInfinity.topology": "SectorLInfinity.TopologyClaim",
    "SectorLInfinity.no_atoms": "SectorLInfinity.NoAtomsClaim",
    "SectorLInfinity.calculus": "SectorLInfinity.CalculusClaim",
    "SectorLInfinity.density": "SectorLInfinity.DensityClaim",
    "SectorLInfinity.supplied": "SectorLInfinity.Supplied",
    "SectorLInfinity.construct": "SectorLInfinity.Target",
    "SectorLInfinity.from_model": "SectorLInfinity.ModelClaim",
    "AtomicSector.event": "AtomicSector.EventClaim",
    "AtomicSector.unit": "AtomicSector.UnitClaim",
    "AtomicSector.line": "AtomicSector.LineClaim",
    "SectorSeparable.tests": "SectorSeparable.TestsClaim",
    "SectorSeparable.words": "SectorSeparable.WordsClaim",
    "SectorSeparable.total": "SectorSeparable.TotalClaim",
    "SectorSeparable.hilbert": "SectorSeparable.HilbertClaim",
    "BorelCoordinates.standard": "BorelCoordinates.CompactToBorel"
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


def prepare():
    script = PREVIOUS / "spectrum.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "BcrEnd", "UvPEnd", SPACES, LIST, CLAIMS, RESULTS, (100, 250))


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
    print("PASS. Rebuilt 121 statement and support modules apart. The sector results require the stated continuum inputs.")


if __name__ == "__main__":
    main()
