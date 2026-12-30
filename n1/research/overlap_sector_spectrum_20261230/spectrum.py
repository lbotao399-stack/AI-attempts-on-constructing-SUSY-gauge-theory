"""Verify the spectral probability model, chiral sign rule and sector rank criterion."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_sector_values_20261230"
SCRIPT = "fab0c7567198f86085f586b4a7014a58af5b4e0355d130eaff32b3fda9895aa9"
PINS = "dde5a7d38a085af67586e33b9dd14e4aaa0fb1c36f14c32d586d82ffa6a9b33f"
LIST = "753630712860fb812f795438a5b7b19e70f3d3b7683d4608fb2630a41284c666"
SPACES = {
    "GsAction": "SectorSpectrum",
    "GsAlgebra": "SectorSpectrum",
    "GsClaim": "SectorSpectrum",
    "GsCoordinates": "SectorSpectrum",
    "GsDensity": "SectorSpectrum",
    "GsEnd": "SectorSpectrum",
    "GsFunctional": "SectorSpectrum",
    "GsPositive": "SectorSpectrum",
    "GsRMK": "SectorSpectrum",
    "GsRegular": "SectorSpectrum",
    "GsSquare": "SectorSpectrum",
    "GsSupport": "SectorSpectrum",
    "GsSymmetry": "SectorSpectrum",
    "CyAE": "CyclicSpectrum",
    "CyBuild": "CyclicSpectrum",
    "CyBundle": "CyclicSpectrum",
    "CyClaim": "CyclicSpectrum",
    "CyCoordinates": "CyclicSpectrum",
    "CyDiagonal": "CyclicSpectrum",
    "CyEnd": "CyclicSpectrum",
    "CyIndicators": "CyclicSpectrum",
    "CyIntegral": "CyclicSpectrum",
    "CyIso": "CyclicSpectrum",
    "CyLeft": "CyclicSpectrum",
    "CyLinear": "CyclicSpectrum",
    "CyMomentClaim": "CyclicSpectrum",
    "CyOnly": "CyclicSpectrum",
    "CyRange": "CyclicSpectrum",
    "CyWitness": "CyclicSpectrum",
    "GaAct": "SectorSymmetry",
    "GaAlgebra": "SectorSymmetry",
    "GaCharges": "SectorSymmetry",
    "GaClaim": "SectorSymmetry",
    "GaComb": "SectorSymmetry",
    "GaCommutant": "SectorSymmetry",
    "GaDistant": "SectorSymmetry",
    "GaEnd": "SectorSymmetry",
    "GaExpectation": "SectorSymmetry",
    "GaFewer": "SectorSymmetry",
    "GaField": "SectorSymmetry",
    "GaLaws": "SectorSymmetry",
    "GaLift": "SectorSymmetry",
    "GaLiftClaim": "SectorSymmetry",
    "GaNorm": "SectorSymmetry",
    "GaNormClaim": "SectorSymmetry",
    "GaNormalize": "SectorSymmetry",
    "GaObservable": "SectorSymmetry",
    "GaOdd": "SectorSymmetry",
    "GaOrbit": "SectorSymmetry",
    "GaPhase": "SectorSymmetry",
    "GaRetract": "SectorSymmetry",
    "GaSecond": "SectorSymmetry",
    "GaSelection": "SectorSymmetry",
    "GaSelectionRule": "SectorSymmetry",
    "GaSource": "SectorSymmetry",
    "GaStable": "SectorSymmetry",
    "GaTests": "SectorSymmetry",
    "GaTotal": "SectorSymmetry",
    "GaUnitary": "SectorSymmetry",
    "GaValues": "SectorSymmetry",
    "SiAuto": "SectorSign",
    "SiChoose": "SectorSign",
    "SiClaim": "SectorSign",
    "SiCut": "SectorSign",
    "SiDistinct": "SectorSign",
    "SiEnd": "SectorSign",
    "SiExchange": "SectorSign",
    "SiFar": "SectorSign",
    "SiField": "SectorSign",
    "SiMixed": "SectorSign",
    "SiMoment": "SectorSign",
    "SiOpen": "SectorSign",
    "SiPairs": "SectorSign",
    "SiPartition": "SectorSign",
    "SiRead": "SectorSign",
    "SiScalar": "SectorSign",
    "SiSector": "SectorSign",
    "SiSign": "SectorSign",
    "SiTarget": "SectorSign",
    "SiTransport": "SectorSign",
    "LoCircle": "LorentzRaw",
    "LoCompactTurn": "LorentzRaw",
    "LoDisplacement": "LorentzRaw",
    "LoLocalChart": "LorentzRaw",
    "LoOrigin": "LorentzRaw",
    "LoOriginClaim": "LorentzRaw",
    "LoPlane": "LorentzRaw",
    "LoRawClaim": "LorentzRaw",
    "LoRawEnd": "LorentzRaw",
    "LoScalarNorm": "LorentzRaw",
    "LoSeedWords": "LorentzRaw",
    "LoSeparate": "LorentzRaw",
    "LoTranslate": "LorentzRaw",
    "LoAllTests": "LorentzScalar",
    "LoCharacterClaim": "LorentzScalar",
    "LoCorePath": "LorentzScalar",
    "LoCriterion": "LorentzScalar",
    "LoDenseTest": "LorentzScalar",
    "LoDualBoost": "LorentzScalar",
    "LoMinimum": "LorentzScalar",
    "LoQuadratic": "LorentzScalar",
    "LoScalarClaim": "LorentzScalar",
    "LoScalarEnd": "LorentzScalar",
    "LoSmallFamily": "LorentzScalar",
    "LoSmallReads": "LorentzScalar",
    "LoSmallShift": "LorentzScalar",
    "LoSmooth": "LorentzScalar",
    "LoTwiceClaim": "LorentzScalar",
    "LoTwoBounds": "LorentzScalar",
    "RkBridge": "SectorRank",
    "RkBundle": "SectorRank",
    "RkCentral": "SectorRank",
    "RkClaims": "SectorRank",
    "RkColumns": "SectorRank",
    "RkData": "SectorRank",
    "RkDiagonal": "SectorRank",
    "RkEnd": "SectorRank",
    "RkExtend": "SectorRank",
    "RkField": "SectorRank",
    "RkFinite": "SectorRank",
    "RkFour": "SectorRank",
    "RkGram": "SectorRank",
    "RkHeat": "SectorRank",
    "RkHeatClaim": "SectorRank",
    "RkInject": "SectorRank",
    "RkL2": "SectorRank",
    "RkLimits": "SectorRank",
    "RkMeasure": "SectorRank",
    "RkModes": "SectorRank",
    "RkParity": "SectorRank",
    "RkRank": "SectorRank",
    "RkResults": "SectorRank",
    "RkResultsProof": "SectorRank",
    "RkThermalClaim": "SectorRank",
    "RkVariance": "SectorRank",
    "HtAtom": "SectorHeat",
    "HtBlocks": "SectorHeat",
    "HtCentral": "SectorHeat",
    "HtClaims": "SectorHeat",
    "HtComparison": "SectorHeat",
    "HtData": "SectorHeat",
    "HtEnd": "SectorHeat",
    "HtFree": "SectorHeat",
    "HtLimit": "SectorHeat",
    "HtMixedClaim": "SectorHeat",
    "HtRows": "SectorHeat",
    "HtSource": "SectorHeat",
    "HtSpectral": "SectorHeat",
    "EqClaim": "SignedMoments",
    "EqPowers": "SignedMoments",
    "EqSelect": "SignedMoments",
    "UvPClaim": "PolynomialHeat",
    "UvPEnd": "PolynomialHeat",
    "UvPRead": "PolynomialHeat"
}
CLAIMS = {
    "GsClaim": "cdafa28694c3bd6c1f28eae0a19cbe45ea9b7ebd0f2cf59bfc6f782e44ff2bad",
    "CyClaim": "638af4abb63b943433c3e16b650d8db850c1f4ff978661cc5d7001fe90d85f3e",
    "CyMomentClaim": "262109e717450aaf4bac43cd936fa36d44a277b2078ca1b7b6646b3c390407d0",
    "GaClaim": "1493ab35ce160210e07178307b360a850e1811f53e28cbd77ad75bbc9c6f43f6",
    "GaCommutant": "0345229ca43e54468c2ac2a1e91ce44094dc54d8a2f6faba5d0d3a9a47c02492",
    "GaLaws": "99797b2b8bb4288bc1781b4cea821bdc751bf732fd81ac3ce8adaddebb5436fd",
    "GaSource": "a7777553c5783b36bb02b4de701a87310bc19517c91afac75d8b560875cfa747",
    "GaNormClaim": "10780ae208c0fb117bd5dbc6d79546a059065e13dded30c7898df429dd1255e7",
    "GaLiftClaim": "d746acc29480756814d878c0d472d506c96f083fbacb14f5b32dfc7614cf1190",
    "GaObservable": "8fd671c1a41cbe51a9ef6ebdd7984cce4eba83af8bfb6f6cc5d9e523802211ad",
    "SiClaim": "b531a2f28a38f7aa6bd33ad73af8d53535bb0d49eff48d6e1ed6458817f7d703",
    "SiSector": "b818015c7311ab6c933bed110ef1f5aee62c7768c8bf73c3c10eaf58c4bfc1bb",
    "SiPairs": "885dadf1e5725be9d691f39167aeec84e7ba37d6592e71854e10a372a9a3588e",
    "SiTarget": "70ad08eca25bd217cf5c3ca75c0565aff96333efe15689b6741562daa849dc9c",
    "LoRawClaim": "b7fd5d7693c7c51c828afef3395e2544521fa28db8c287ca65dbab87dff36d78",
    "LoOriginClaim": "17323900599b170812cc6a48a61992ec95afcb05403053647f50cb65b03bab14",
    "LoScalarClaim": "14d4d68c38970442a45235c4098eece610b6ba468a411b8f95decb942380852b",
    "LoTwiceClaim": "8ffc12e92ba7758add2d707651a43e81f4e2541ed651f322a138343207bb7a8f",
    "LoCharacterClaim": "abf83f26bf3965b1acd8f4f0ba8ed3673249c338f8b0ce7bcd61f286ec0c4c34",
    "RkData": "f46b27a1c4b6a9e98a99db48b701c2e6d8de5f6ab5e25774fa3c4c403af1464f",
    "RkClaims": "216c3604f65ed96717f2da4c2e8c7be5b920fc4735376d53065fc24c2f4ebc85",
    "RkHeatClaim": "edc4b1e3fdeae873f01d767865cae40224de8625a69c9507ae79adb0d3acafde",
    "RkThermalClaim": "f67b6ea49832cb9c6f6391832a422d2e447045b4a1d50ce26886a94d33107f60",
    "RkResults": "9cd0fb20d02cdb4f2350be06b96c430c81669461cf49b355199e19bf09e52ace",
    "HtData": "fc997981503491248253ca2fccd701c996805c1ca7aa6d4503da0d3ca80fe7ec",
    "HtClaims": "139f38e52bb344d6c7ccf2f4639ed931c3f0686ee91dfa1aa08f2a60a93a91f2",
    "HtMixedClaim": "da47c79163e6ca226528d57af2d6df0c32cf8880fb5956afd8cf1e8cd08983e2",
    "HtBlocks": "edb349e25e87cf5fbc235f594cadd0576cd8aa95bab16959d4aad416e8df14a7",
    "EqClaim": "d024f81d2f7d588290c8d4b436be1d93357f718912389300f5dd57189877e550",
    "UvPClaim": "869916e27f01961c02cf05dfaa775ebb343df2bf7a4e1e478381e626e710da64"
}
RESULTS = {
    "SectorSpectrum.spectrum_model": "SectorSpectrum.SpectrumClaim",
    "CyclicSpectrum.cyclic": "CyclicSpectrum.CyclicClaim",
    "CyclicSpectrum.coordinates": "CyclicSpectrum.CoordinateClaim",
    "CyclicSpectrum.integrated": "CyclicSpectrum.MomentClaim",
    "SectorSymmetry.unitary": "SectorSymmetry.UnitaryClaim",
    "SectorSymmetry.action": "SectorSymmetry.VacuumClaim",
    "SectorSymmetry.norms": "SectorSymmetry.NormClaim",
    "SectorSymmetry.from_words": "SectorSymmetry.RawClaim",
    "SectorSymmetry.charges": "SectorSymmetry.ChargeClaim",
    "SectorSymmetry.fewer": "SectorSymmetry.FewerClaim",
    "SectorSymmetry.automorphism": "SectorSymmetry.AutomorphismClaim",
    "SectorSymmetry.normalize": "SectorSymmetry.NormalClaim",
    "SectorSymmetry.covariance": "SectorSymmetry.CovarianceClaim",
    "SectorSymmetry.odd_moments": "SectorSymmetry.OddClaim",
    "SectorSymmetry.second": "SectorSymmetry.SecondClaim",
    "SectorSymmetry.lift": "SectorSymmetry.LiftClaim",
    "SectorSymmetry.separation": "SectorSymmetry.SeparationClaim",
    "SectorSymmetry.selection": "SectorSymmetry.SelectionClaim",
    "SectorSymmetry.construct": "SectorSymmetry.Target",
    "SectorSign.fields": "SectorSign.FieldClaim",
    "SectorSign.transport": "SectorSign.TransportClaim",
    "SectorSign.read_values": "SectorSign.ReadClaim",
    "SectorSign.distinct": "SectorSign.DistinctClaim",
    "SectorSign.pairs": "SectorSign.PairClaim",
    "SectorSign.realized": "SectorSign.RealizationClaim",
    "SectorSign.signed": "SectorSign.SignClaim",
    "SectorSign.sign_model": "SectorSign.ModelClaim",
    "SectorSign.from_spectrum": "SectorSign.FromSpectrum",
    "LorentzRaw.circles": "LorentzRaw.CircleClaim",
    "LorentzRaw.origin": "LorentzRaw.OriginClaim",
    "LorentzRaw.odd": "LorentzRaw.OddClaim",
    "LorentzRaw.group": "LorentzRaw.RawGroup",
    "LorentzScalar.small": "LorentzScalar.SmallClaim",
    "LorentzScalar.twice": "LorentzScalar.TwiceClaim",
    "LorentzScalar.criterion": "LorentzScalar.Criterion",
    "LorentzScalar.extension": "LorentzScalar.ScalarClaim",
    "LorentzScalar.group": "LorentzScalar.ScalarGroup",
    "SectorRank.common_limit": "SectorRank.CommonLimit",
    "SectorRank.theorem5": "SectorRank.Theorem5",
    "SectorRank.estimate14": "SectorRank.Estimate14",
    "SectorRank.vanishing_error": "SectorRank.VanishingError",
    "SectorRank.finite_tests": "SectorRank.FiniteTests",
    "SectorRank.stable_rank": "SectorRank.StableRank",
    "SectorRank.thermal5": "SectorRank.HeatTheorem5",
    "SectorHeat.central": "SectorHeat.CentralClaim",
    "SectorHeat.free": "SectorHeat.FreeLimit",
    "SectorHeat.atom": "SectorHeat.AtomClaim",
    "SectorHeat.comparison": "SectorHeat.HeatComparison",
    "SectorHeat.joint": "SectorHeat.JointClaim",
    "SectorHeat.error_bound": "SectorHeat.ErrorClaim",
    "SectorHeat.free_comparison": "SectorHeat.VacuumComparison",
    "SectorHeat.sectors": "SectorHeat.SectorClaim",
    "SignedMoments.selection": "SignedMoments.SelectionClaim",
    "PolynomialHeat.test": "PolynomialHeat.TestClaim",
    "PolynomialHeat.limits": "PolynomialHeat.LimitClaim"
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
    script = PREVIOUS / "values.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "UvPEnd", "PvEnd", SPACES, LIST, CLAIMS, RESULTS, (154, 398))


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
    print("PASS. Rebuilt 102 statement and support modules apart. The sector results require the stated continuum inputs.")


if __name__ == "__main__":
    main()
