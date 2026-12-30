"""Verify the common positive-word Hilbert space, time evolution, and conditional field reconstruction."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_sector_fibres_20261230"
SCRIPT = "a852b8cf94097b070402b6897669439b214ffc94560462ccf0e0edff4560b93d"
PINS = "039f87f4d3e78ff53b219f17bb70e19b89937441c95f5ee713837d9fe8b5ffbb"
LIST = "2a8a60297fafe53762a66528d5bf4b20884d9cb6cf0801bee409c6d500d79c92"
SPACES = {
    "FoEClaim": "EuclideanEnergy",
    "FoECold": "EuclideanEnergy",
    "FoECov": "EuclideanEnergy",
    "FoEDense": "EuclideanEnergy",
    "FoEDerivative": "EuclideanEnergy",
    "FoEEnd": "EuclideanEnergy",
    "FoEFrame": "EuclideanEnergy",
    "FoEGen": "EuclideanEnergy",
    "FoEMean": "EuclideanEnergy",
    "FoEOrbit": "EuclideanEnergy",
    "FoEPos": "EuclideanEnergy",
    "OsBound": "OsReflection",
    "OsChange": "OsReflection",
    "OsClaim": "OsReflection",
    "OsComplete": "OsReflection",
    "OsCone": "OsReflection",
    "OsCorrectionClaim": "OsReflection",
    "OsEnd": "OsReflection",
    "OsForm": "OsReflection",
    "OsHermitian": "OsReflection",
    "OsLimit": "OsReflection",
    "OsMatrix": "OsReflection",
    "OsOrder": "OsReflection",
    "OsPhase": "OsReflection",
    "OsPreserve": "OsReflection",
    "OsQuotient": "OsReflection",
    "OsReconstruct": "OsReflection",
    "OsSigns": "OsReflection",
    "OsSpace": "OsReflection",
    "OsSpaceClaim": "OsReflection",
    "ToVBound": "EuclideanTotal",
    "ToVClaim": "EuclideanTotal",
    "ToVEnd": "EuclideanTotal",
    "ToVField": "EuclideanTotal",
    "ToVGraph": "EuclideanTotal",
    "ToVPacket": "EuclideanTotal",
    "ToVSpace": "EuclideanTotal",
    "ToVStable": "EuclideanTotal",
    "ToVTotal": "EuclideanTotal",
    "ToVWord": "EuclideanTotal",
    "FdAdjoint": "FieldReconstruction",
    "FdApprox": "FieldReconstruction",
    "FdClaim": "FieldReconstruction",
    "FdCompact": "FieldReconstruction",
    "FdContinuity": "FieldReconstruction",
    "FdCut": "FieldReconstruction",
    "FdCutClaim": "FieldReconstruction",
    "FdDetect": "FieldReconstruction",
    "FdDual": "FieldReconstruction",
    "FdEnd": "FieldReconstruction",
    "FdGraded": "FieldReconstruction",
    "FdGraph": "FieldReconstruction",
    "FdLorentz": "FieldReconstruction",
    "FdMove": "FieldReconstruction",
    "FdPair": "FieldReconstruction",
    "FdProduct": "FieldReconstruction",
    "FdRegular": "FieldReconstruction",
    "FdStable": "FieldReconstruction",
    "FdStar": "FieldReconstruction",
    "FdTail": "FieldReconstruction",
    "FdTarget": "FieldReconstruction",
    "FdTruncate": "FieldReconstruction",
    "FdWeak": "FieldReconstruction",
    "ToVSClaim": "EuclideanTotal",
    "ToVSEnd": "EuclideanTotal",
    "ToVSExtend": "EuclideanTotal",
    "ToVSHull": "EuclideanTotal",
    "ToVSMove": "EuclideanTotal",
    "ToVSSlot": "EuclideanTotal",
    "OsAdjoint": "OsReflection",
    "OsBuild": "OsReflection",
    "OsDense": "OsReflection",
    "OsDyadic": "OsReflection",
    "OsEncoded": "OsReflection",
    "OsEntries": "OsReflection",
    "OsEstimate": "OsReflection",
    "OsFactor": "OsReflection",
    "OsLaws": "OsReflection",
    "OsMotionClaim": "OsReflection",
    "OsMotionEnd": "OsReflection",
    "OsPush": "OsReflection",
    "OsRates": "OsReflection",
    "OsStrong": "OsReflection",
    "OsTranslate": "OsReflection",
    "OsUniform": "OsReflection",
    "OsUnitary": "OsReflection",
    "FdEnergy": "FieldReconstruction",
    "FdEnergyClaim": "FieldReconstruction",
    "FdEnergyEnd": "FieldReconstruction",
    "FdEnergyStep": "FieldReconstruction",
    "FdEnergyTarget": "FieldReconstruction",
    "FdEstimate": "FieldReconstruction",
    "FdGenerator": "FieldReconstruction",
    "EuhBoundary": "EuclideanHeat",
    "EuhChar": "EuclideanHeat",
    "EuhClaim": "EuclideanHeat",
    "EuhIntegral": "EuclideanHeat",
    "EuhLaplace": "EuclideanHeat",
    "EuhMatch": "EuclideanHeat",
    "EuhStrip": "EuclideanHeat",
    "OsDomain": "OsReflection",
    "OsExtendPair": "OsReflection",
    "OsFlip": "OsReflection",
    "OsGraph": "OsReflection",
    "OsInsert": "OsReflection",
    "OsInside": "OsReflection",
    "OsPrepend": "OsReflection",
    "OsRawPair": "OsReflection",
    "OsSlabClaim": "OsReflection",
    "OsSlabEnd": "OsReflection",
    "OsClock": "OsReflection",
    "OsClockCalc": "OsReflection",
    "OsClockComm": "OsReflection",
    "OsClockCont": "OsReflection",
    "OsClockEigen": "OsReflection",
    "OsClockExtend": "OsReflection",
    "OsClockFixed": "OsReflection",
    "OsClockGroup": "OsReflection",
    "OsClockMerge": "OsReflection",
    "OsClockStrong": "OsReflection",
    "OsDenseTime": "OsReflection",
    "OsInjective": "OsReflection",
    "OsRealClaim": "OsReflection",
    "OsRealEnd": "OsReflection",
    "PwrClaim": "HeatPower",
    "PwrEnd": "HeatPower",
    "PwrNat": "HeatPower",
    "PwrRational": "HeatPower",
    "HcvClaim": "HeatCurve",
    "HcvCurve": "HeatCurve",
    "HcvCut": "HeatCurve",
    "HcvEnd": "HeatCurve",
    "HcvRange": "HeatCurve",
    "HcvUniform": "HeatCurve",
    "UsEClaim": "CommonReconstruction",
    "UsEEnd": "CommonReconstruction",
    "ToVIClaim": "OSInsertion",
    "ToVICover": "OSInsertion",
    "ToVIEnd": "OSInsertion",
    "ToVIGram": "OSInsertion",
    "ToVIHeat": "OSInsertion",
    "ToVIInput": "OSInsertion",
    "ToVIIntegral": "OSInsertion",
    "ToVIPacket": "OSInsertion",
    "ToVIPoint": "OSInsertion",
    "ToVISmear": "OSInsertion",
    "ToVIWeak": "OSInsertion",
    "ToVPClaim": "OSInsertion",
    "ToVPColumns": "OSInsertion",
    "ToVPConverge": "OSInsertion",
    "ToVPDirect": "OSInsertion",
    "ToVPDouble": "OSInsertion",
    "ToVPEnd": "OSInsertion",
    "ToVPInput": "OSInsertion",
    "ToVPMean": "OSInsertion",
    "ToVPMeasurable": "OSInsertion",
    "ToVPResult": "OSInsertion",
    "ToVPTime": "OSInsertion",
    "ToVTClaim": "OSInsertion",
    "ToVTEnd": "OSInsertion",
    "ToVTEuclidean": "OSInsertion",
    "ToVTFamily": "OSInsertion",
    "ToVTHeat": "OSInsertion",
    "ToVTInput": "OSInsertion",
    "ToVTShift": "OSInsertion",
    "ToVTTensor": "OSInsertion",
    "FdHeatClaim": "FieldReconstruction",
    "FdHeatCommute": "FieldReconstruction",
    "FdHeatDeriv": "FieldReconstruction",
    "FdHeatEnd": "FieldReconstruction",
    "FdHeatError": "FieldReconstruction",
    "FdHeatGain": "FieldReconstruction",
    "FdHeatGraph": "FieldReconstruction",
    "FdHeatLimit": "FieldReconstruction",
    "FdHeatPhase": "FieldReconstruction",
    "FdHeatQuadratic": "FieldReconstruction",
    "FdHeatSymbol": "FieldReconstruction",
    "FdHeatTotal": "FieldReconstruction",
    "FdOsClaim": "FieldReconstruction",
    "FdOsEnd": "FieldReconstruction",
    "FdOsRetreat": "FieldReconstruction",
    "FdOsSpan": "FieldReconstruction",
    "OsCombine": "OsReflection",
    "OsFourBuild": "OsReflection",
    "OsFourClaim": "OsReflection",
    "OsFourEnd": "OsReflection",
    "OsFourRead": "OsReflection",
    "OsFourUnique": "OsReflection",
    "OsMixTimes": "OsReflection",
    "OsSplit": "OsReflection",
    "FdTestClaim": "FieldReconstruction",
    "FdTestEnd": "FieldReconstruction",
    "FdTestForms": "FieldReconstruction",
    "FdTestLift": "FieldReconstruction",
    "OsConeAction": "OsReflection",
    "OsConeAngle": "OsReflection",
    "OsConeClaim": "OsReflection",
    "OsConeCompact": "OsReflection",
    "OsConeEnd": "OsReflection",
    "OsConeReduction": "OsReflection",
    "OsConeWord": "OsReflection",
    "CteAnalytic": "CommonTime",
    "CteBare": "CommonTime",
    "CteBuildClaim": "CommonTime",
    "CteClaim": "CommonTime",
    "CteData": "CommonTime",
    "CteEnd": "CommonTime",
    "CteShift": "CommonTime",
    "CteTransfer": "CommonTime",
    "CteWordClaim": "CommonTime",
    "CteWordEnd": "CommonTime"
}
CLAIMS = {
    "FoEClaim": "c81875e69a00da562821c098aef80a005644dcb0b99a01561e9dcb48860903ce",
    "OsClaim": "6443cdfe259d43868dd88f7dedfdba1b9da2683b4da25191065d436f5fb4937f",
    "OsSpaceClaim": "4542a9cd7a558af7e466da4266ee178e7f0dc775d03ba5535567483284a01094",
    "OsCorrectionClaim": "6f944054f1aad424b69d84a0d6f35ac7b1b27dea0272a4ff2885cc2f274d3961",
    "ToVClaim": "5cefce2c0319f31291685ae5cc7bd5bf5e50e766a6d3b76e02fbcb732297cd27",
    "ToVBound": "446ac707e295b785083a53c64a8ea1905a72d11ce06e97d6e46dff4407cc3293",
    "FdClaim": "c86b3258f980921840e4ac9e3732a4faef943cd5e3b27079499aaeeb831f45ae",
    "FdWeak": "ea9ed276c08944562155e5650a676ac9e4661120753ccfa27e2e6ab3df393c87",
    "FdCutClaim": "51e36198c3099a8946345cb270b2912d9316cdd7feb7c27d1452acbbd0769c7d",
    "FdTarget": "8dbc568853116f4adf7ae934b395f21f66aac7473ba157d2b31d1a5cfae3a448",
    "ToVSClaim": "8c7874032bc70e9813509d80f3a47592e2d71bc9c54feed3fcd7cf8af3fe07d5",
    "OsMotionClaim": "e44492d940178f3d15d7590bc16c5d9c2f53fccbda2affdac963f8fc3912b420",
    "OsEncoded": "cabee65d330acb3000c45887aeee7c0a194925c7124cf2cf2b70f90ba43d0725",
    "FdEnergyClaim": "14ce45ed3b00dfd6a9f84b42e9b5d4fbf9a8650433e5932b6aad918405236144",
    "FdEnergyTarget": "4be790700a5ce66989c599291a6b461ccf776c4ed3bb83157a22b0c7b39ba6b2",
    "EuhClaim": "e8d89b24b367dc44db1483c89a2860beeccb1bc5fbbf221ad38af98274d29590",
    "OsSlabClaim": "e219c1788b67b0543cbf439dff7f6594e960f69a4d10f922bde8a44b32488bea",
    "OsRealClaim": "0458095233fb1543af62d061fcdf7900557af82b48116e203ec37d689ecbf50a",
    "PwrClaim": "d4e3780def7a580d6bdf40a27d2cbef9dae9e3f3c601d5afce300de8e6904694",
    "HcvClaim": "7029a9527cb6f5a235e422451b262b07b246401290e8ab66cfe53384a7969ae9",
    "UsEClaim": "b85fcdaf46b9b741ba9956a33436b4d0a23234d89606ddcc4f8e0967160d0493",
    "ToVIInput": "01a6c92b2d251e0556d5175f59bf132640260ca9b6d1a4b57afa9a4e1e7fb4bc",
    "ToVIClaim": "e7ab3f69f6d7daa2770f2dbe0628b0277634b8520cd6b47ec249a29ce649dce3",
    "ToVPInput": "f3414d50597046f1844dd34ad5b8d2e9de8c61b58cfae442610233aa60035e6d",
    "ToVPClaim": "0bb717ba5cdf5845601824038bdb43da7c23896ec1902ed3fd9b376436ae4700",
    "ToVPResult": "d4e031d3d873c0d67ad9152d084a4b9d09d836da12fff9be2b567f3cf6c54606",
    "ToVTInput": "e755649941f6aa2b2dc6db2ec91a8367ff5c986522fa67968f2c15762a81837b",
    "ToVTClaim": "8c7b4f8d565559e5473c90c250d52d38710bbb5537779a3fa8093f4f4a77274d",
    "FdHeatClaim": "a439701f3d9631684c5bb49ba53716538676a020fb07a2d512189b6196f7d879",
    "FdOsClaim": "e093e2e1e82d9a71c0b9163a7a21371a8f1dd1390224dcacbdfd9e879c696fee",
    "OsFourClaim": "92f5ffbf8aed7acff61f3e883cf2eb42036b05173968629d89a6f8aa9566653c",
    "FdTestClaim": "58ec323fa10fcc28cd65f52732865038b2e13422ec28451fcbaddc8852a83dc6",
    "OsConeClaim": "f8ab2431cc768309e7af66470db3169d35df9e42f650310210cba0bc76e171ac",
    "CteClaim": "8688e7c0e52fafd243bda707b8d4ee8b6b499b447997e3893bc617f4c1cf1bc6",
    "CteData": "b85d77750459c64cbb8976c3dba884fd531fddf04d33a3d6ef6649f403ffcd9f",
    "CteWordClaim": "d0a3497c45d4dedc73d51584ce2ad06a8b1bc3c7025555e470509bb8237c00a8",
    "CteBuildClaim": "8175a603829887f6c949ba55f94f08d9d10df66349d3e517ab5fec453037697a"
}
RESULTS = {
    "EuclideanEnergy.positive": "EuclideanEnergy.PositiveClaim",
    "EuclideanEnergy.spectrum": "EuclideanEnergy.SpectrumClaim",
    "EuclideanEnergy.vacuum": "EuclideanEnergy.VacuumClaim",
    "OsReflection.signs": "OsReflection.SignClaim",
    "OsReflection.limits": "OsReflection.LimitClaim",
    "OsReflection.matrices": "OsReflection.MatrixClaim",
    "OsReflection.error": "OsReflection.ErrorClaim",
    "OsReflection.inherit_order": "OsReflection.InheritClaim",
    "OsReflection.change_words": "OsReflection.ChangeClaim",
    "OsReflection.space": "OsReflection.SpaceClaim",
    "OsReflection.reconstruct": "OsReflection.ReconstructionClaim",
    "OsReflection.from_cutoffs": "OsReflection.CutoffClaim",
    "EuclideanTotal.points_of_bound": "EuclideanTotal.WeakPointsClaim",
    "EuclideanTotal.points": "EuclideanTotal.PointsClaim",
    "EuclideanTotal.from_bound": "EuclideanTotal.BoundClaim",
    "EuclideanTotal.total": "EuclideanTotal.TotalClaim",
    "EuclideanTotal.consequences": "EuclideanTotal.Consequences",
    "FieldReconstruction.core": "FieldReconstruction.CoreClaim",
    "FieldReconstruction.adjoints": "FieldReconstruction.StarClaim",
    "FieldReconstruction.translations": "FieldReconstruction.MoveClaim",
    "FieldReconstruction.regular": "FieldReconstruction.RegularClaim",
    "FieldReconstruction.stable": "FieldReconstruction.StableClaim",
    "FieldReconstruction.compact": "FieldReconstruction.CutClaim",
    "FieldReconstruction.lorentz": "FieldReconstruction.LorentzClaim",
    "FieldReconstruction.pair": "FieldReconstruction.PairClaim",
    "FieldReconstruction.graded": "FieldReconstruction.GradedClaim",
    "FieldReconstruction.reconstruct": "FieldReconstruction.Target",
    "EuclideanTotal.small": "EuclideanTotal.SmallClaim",
    "EuclideanTotal.small_consequences": "EuclideanTotal.SmallConsequences",
    "OsReflection.action": "OsReflection.ActionClaim",
    "OsReflection.motion": "OsReflection.MotionClaim",
    "FieldReconstruction.generator": "FieldReconstruction.GeneratorClaim",
    "FieldReconstruction.propagate": "FieldReconstruction.OrderClaim",
    "FieldReconstruction.energy": "FieldReconstruction.EnergyClaim",
    "FieldReconstruction.energy_from_core": "FieldReconstruction.EnergyTarget",
    "EuclideanHeat.identify": "EuclideanHeat.Identification",
    "EuclideanHeat.formula": "EuclideanHeat.Formula",
    "OsReflection.slab": "OsReflection.SlabClaim",
    "OsReflection.full": "OsReflection.FullClaim",
    "OsReflection.time_evolution": "OsReflection.RealClaim",
    "OsReflection.merge": "OsReflection.MergeClaim",
    "HeatPower.power": "HeatPower.PowerClaim",
    "HeatCurve.analytic_time": "HeatCurve.AnalyticClaim",
    "HeatCurve.continuation": "HeatCurve.CurveClaim",
    "CommonReconstruction.seed": "CommonReconstruction.SeedClaim",
    "CommonReconstruction.sectors": "CommonReconstruction.SectorClaim",
    "OSInsertion.packet": "OSInsertion.PacketClaim",
    "OSInsertion.reflection": "OSInsertion.ReflectionClaim",
    "OSInsertion.core": "OSInsertion.CoreClaim",
    "OSInsertion.direct": "OSInsertion.DirectClaim",
    "OSInsertion.full": "OSInsertion.FullClaim",
    "OSInsertion.profiles": "OSInsertion.ProfilesClaim",
    "OSInsertion.heat_from_tests": "OSInsertion.HeatFromTests",
    "OSInsertion.from_tests": "OSInsertion.FromTests",
    "OSInsertion.word_tests": "OSInsertion.WordTestsClaim",
    "OSInsertion.tests": "OSInsertion.TestsClaim",
    "FieldReconstruction.smoothing": "FieldReconstruction.SmoothingClaim",
    "FieldReconstruction.heat_core": "FieldReconstruction.HeatCoreClaim",
    "FieldReconstruction.span_core": "FieldReconstruction.SpanCoreClaim",
    "FieldReconstruction.retreat": "FieldReconstruction.RetreatClaim",
    "FieldReconstruction.thermal_words": "FieldReconstruction.ThermalWordsClaim",
    "FieldReconstruction.os_core": "FieldReconstruction.OsCoreClaim",
    "OsReflection.four": "OsReflection.FourClaim",
    "OsReflection.translations_unique": "OsReflection.UniqueTranslationsClaim",
    "OsReflection.spacetime": "OsReflection.SpacetimeClaim",
    "FieldReconstruction.word_tests": "FieldReconstruction.WordTestsClaim",
    "FieldReconstruction.reconstruct_words": "FieldReconstruction.WordReconstructionClaim",
    "OsReflection.cone": "OsReflection.ConeClaim",
    "OsReflection.exhaustion": "OsReflection.ExhaustionClaim",
    "OsReflection.angle": "OsReflection.AngleClaim",
    "CommonTime.transfer": "CommonTime.TransferClaim",
    "CommonTime.words": "CommonTime.WordClaim",
    "CommonTime.build": "CommonTime.BuildClaim"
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
    script = PREVIOUS / "fibres.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "CteEnd", "BcrEnd", SPACES, LIST, CLAIMS, RESULTS, (211, 628))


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
    print("PASS. Rebuilt 158 statement and support modules apart. The reconstruction retains the listed analytic and field hypotheses.")


if __name__ == "__main__":
    main()
