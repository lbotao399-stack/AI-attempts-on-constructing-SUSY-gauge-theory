"""Verify the spatial kernel, sharp-time forms and smeared fields from scalar word and slab tests."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_rotation_groups_20261230"
SCRIPT = "d85f0f85ab93ffdbf5a249e80b178eaf6f217bff8728ba6217f158faccd52455"
PINS = "498a81a93c91a456f5270e53bdb937d3c36ceeaa1bae499c2a60f107815b79b3"
LIST = "5df3ceab6e165f30aa7dc484073946f4ea4281bf31325b23540741c95c0e7f92"
SPACES = {
    "FdDomainAdjoint": "FieldReconstruction",
    "FdDomainClaim": "FieldReconstruction",
    "FdDomainDeriv": "FieldReconstruction",
    "FdDomainEnd": "FieldReconstruction",
    "FdDomainRatio": "FieldReconstruction",
    "FdDomainSymbol": "FieldReconstruction",
    "FdDomainUniform": "FieldReconstruction",
    "SlbAdjoint": "SlabFields",
    "SlbClaim": "SlabFields",
    "SlbDyadic": "SlabFields",
    "SlbEnd": "SlabFields",
    "SlbExtend": "SlabFields",
    "SlbGrowth": "SlabFields",
    "SlbRateClaim": "SlabFields",
    "SlbRates": "SlabFields",
    "EbClaim": "InsertionEstimate",
    "EbEnd": "InsertionEstimate",
    "EbField": "InsertionEstimate",
    "EbLimit": "InsertionEstimate",
    "EbOrder": "InsertionEstimate",
    "EbRange": "InsertionEstimate",
    "EbTransfer": "InsertionEstimate",
    "EbWCauchy": "WordEstimate",
    "EbWClaim": "WordEstimate",
    "EbWColumns": "WordEstimate",
    "EbWEnd": "WordEstimate",
    "EbWExtend": "WordEstimate",
    "EbWGraph": "WordEstimate",
    "EbWSums": "WordEstimate",
    "EbWTime": "WordEstimate",
    "EbWTimeAtom": "WordEstimate",
    "EbWUnique": "WordEstimate",
    "FdBuildAssemble": "FieldReconstruction",
    "FdBuildBound": "FieldReconstruction",
    "FdBuildClaim": "FieldReconstruction",
    "FdBuildEnd": "FieldReconstruction",
    "FdBuildRiesz": "FieldReconstruction",
    "FdBuildSmooth": "FieldReconstruction",
    "FdGramApprox": "FieldReconstruction",
    "FdGramClaim": "FieldReconstruction",
    "FdGramEnd": "FieldReconstruction",
    "FdGramFinite": "FieldReconstruction",
    "FdLawBuild": "FieldReconstruction",
    "FdLawClaim": "FieldReconstruction",
    "FdLawEnd": "FieldReconstruction",
    "FdLawLocal": "FieldReconstruction",
    "FdLawMotion": "FieldReconstruction",
    "FdLawRead": "FieldReconstruction",
    "FdLawTests": "FieldReconstruction",
    "FdLawUnique": "FieldReconstruction",
    "FdBasicClaim": "FieldReconstruction",
    "FdBasicEnd": "FieldReconstruction",
    "EbDAtomic": "WordShift",
    "EbDClaim": "WordShift",
    "EbDDifference": "WordShift",
    "EbDEnd": "WordShift",
    "EbDError": "WordShift",
    "EbDExp": "WordShift",
    "EbDInverse": "WordShift",
    "EbDRealize": "WordShift",
    "EbDSymbol": "WordShift",
    "SrcClaim": "CommonFields",
    "SrcEnd": "CommonFields",
    "SrcLabels": "CommonFields",
    "EbYBack": "SlabTransfer",
    "EbYBlock": "SlabTransfer",
    "EbYClaim": "SlabTransfer",
    "EbYDiff": "SlabTransfer",
    "EbYEnd": "SlabTransfer",
    "EbYHeat": "SlabTransfer",
    "EbYIncrement": "SlabTransfer",
    "EbYLimit": "SlabTransfer",
    "EbYLow": "SlabTransfer",
    "EbYPower": "SlabTransfer",
    "EbYRate": "SlabTransfer",
    "EbYShift": "SlabTransfer",
    "EbYSlice": "SlabTransfer",
    "FdSharpClaim": "FieldReconstruction",
    "FdSharpDecay": "FieldReconstruction",
    "FdSharpEnd": "FieldReconstruction",
    "FdSharpGrowth": "FieldReconstruction",
    "FdSharpIntegral": "FieldReconstruction",
    "FdSharpJoint": "FieldReconstruction",
    "FdSharpMatrix": "FieldReconstruction",
    "FdSharpOrbit": "FieldReconstruction",
    "FdSharpOrderClaim": "FieldReconstruction",
    "FdSharpPair": "FieldReconstruction",
    "FdSharpRate": "FieldReconstruction",
    "FdSharpRead": "FieldReconstruction",
    "FdSharpTime": "FieldReconstruction",
    "FdSharpTransport": "FieldReconstruction",
    "FdSharpWeight": "FieldReconstruction",
    "FdPlaneClaim": "FieldReconstruction",
    "FdPlaneDense": "FieldReconstruction",
    "FdPlaneEnd": "FieldReconstruction",
    "FdPlaneProfile": "FieldReconstruction",
    "FdPlaneSpace": "FieldReconstruction",
    "FdPlaneSym": "FieldReconstruction",
    "HotClaim": "CommonFields",
    "HotEnd": "CommonFields",
    "HotFinal": "CommonFields",
    "FdTraceBound": "FieldReconstruction",
    "FdTraceCell": "FieldReconstruction",
    "FdTraceClaim": "FieldReconstruction",
    "FdTraceEnd": "FieldReconstruction",
    "FdTraceGrid": "FieldReconstruction",
    "FdTracePartial": "FieldReconstruction",
    "FdTraceRealClaim": "FieldReconstruction",
    "FdTraceSpace": "FieldReconstruction",
    "FdTraceTests": "FieldReconstruction",
    "FdTraceWeight": "FieldReconstruction",
    "EbCClaim": "SlabCoefficients",
    "EbCEnd": "SlabCoefficients",
    "EbCForm": "SlabCoefficients",
    "EbCHeat": "SlabCoefficients",
    "EbCSum": "SlabCoefficients",
    "EbCTerm": "SlabCoefficients",
    "FdSlabClaim": "FieldReconstruction",
    "FdSlabEnd": "FieldReconstruction",
    "FdSlabGram": "FieldReconstruction",
    "FdSlabGrid": "FieldReconstruction",
    "FdSlabOsClaim": "FieldReconstruction",
    "FdContactClaim": "FieldReconstruction",
    "FdContactCost": "FieldReconstruction",
    "FdContactData": "FieldReconstruction",
    "FdContactEnd": "FieldReconstruction",
    "FdContactLimit": "FieldReconstruction",
    "FdContactSeq": "FieldReconstruction",
    "EbPBoard": "SlabDensity",
    "EbPClaim": "SlabDensity",
    "EbPCost": "SlabDensity",
    "EbPEnd": "SlabDensity",
    "EbPWidth": "SlabDensity",
    "TchClaim": "CommonFields",
    "TchEnd": "CommonFields",
    "FdLetterAdjoint": "FieldReconstruction",
    "FdLetterClaim": "FieldReconstruction",
    "FdLetterData": "FieldReconstruction",
    "FdLetterEnd": "FieldReconstruction",
    "FdLetterMove": "FieldReconstruction",
    "FdLetterSlide": "FieldReconstruction",
    "FdLetterTest": "FieldReconstruction",
    "WrdClaim": "CommonFields",
    "WrdEnd": "CommonFields",
    "EbTAction": "SlabTrace",
    "EbTClaim": "SlabTrace",
    "EbTDelta": "SlabTrace",
    "EbTDensity": "SlabTrace",
    "EbTEnd": "SlabTrace",
    "EbTJet": "SlabTrace",
    "EbTSide": "SlabTrace",
    "FdTwoClaim": "FieldReconstruction",
    "FdTwoEnd": "FieldReconstruction",
    "FdTwoRate": "FieldReconstruction",
    "RateClaim": "CommonFields",
    "RateEnd": "CommonFields"
}
CLAIMS = {
    "GoT.Stmt.FieldTranslation": "ee65a32b5e18f8fcf64911e2be4502e2285210559f7f91f78c1e9755a28445af",
    "GoT.Stmt.RealFormDense": "1b01e054d985c89b81cdfc3febb14168b4b377be426ca9641a98cea11323e64e",
    "GoT.Stmt.LabelAlgebra": "1d83dbbb6d8d7114b1bfa8a0922aecf9403e096b5882aa9006399d55e5a83fef",
    "GoT.Stmt.AdjointAlgebra": "3c5b2a781930a14f83f2a4881c70b62c494ad4c889d42f3bcc5f58a8b3b016bf",
    "GoT.Stmt.RotationCovariance": "996773a5dceac1953aaa27095c960613752fca843fda11de03af1e47cad82ef6",
    "GoT.Stmt.StaticField": "1bbe86dc99675383bc9783f7f78db4a3c81a93207589a281553357385a299c6a",
    "GoT.Sanity": "83b99e81204c819bf97fc0891418449d6b5437b64490551da9de93d3d4f9697e",
    "GoT.Lib.Labels": "23a567bd5664e4f1621af0e101623b0fc78d921656e3be518ceedb878aa50617",
    "GoT.Lib.Move": "af8d5766e741c15693b62e5512b3b426a107f07214ebe2b2b09ade7a5d958dba",
    "GoT.Lib.Deriv": "fb409fd539066fe996917445c24ae045f6c7cd8d0de227ae12cb1e7471e3666a",
    "OsTranslate": "091b6313cc25632e368820465f0b7511aadb9141b17bda4cc86b1237ff7fdff2",
    "FdDomainClaim": "14b3bdbea811db5e9ff5644c283bee46017623db8c01007dee465f31d25a17ab",
    "SlbClaim": "79313108d9dc3ca72e595a676d14820a8f77e627a2c2105b99d1fc00b2d1b92d",
    "SlbRateClaim": "1d7f8b88f525f9ba6696ecee185d31dfe7dceac0e04d301d90165211a26c0513",
    "EbClaim": "82f9f2f3f84953bff9f93608eaf452175722217df2097ba3afe2540a4ed789f2",
    "EbOrder": "1053978963a9ec3636bcce3538e99d8c78662528baa5a804dc00eb2735690fc5",
    "EbWClaim": "4fad497feb0fb5d10a4fee7b658e9f64987d46ed16bc919afff8269693637279",
    "FdBuildClaim": "55b6f8e3dff11a10345c78af9f516c596cc53e9c107c8c986bed42416bca5223",
    "FdGramClaim": "7b63aaa0bc9ebff0a3d6e1c8d03ae214e89d023f081c809231262e9e64f7dba1",
    "FdLawTests": "014fd236246806dbf1973e585ccfbd5a47a9bc14596742a77bcd833db2c7bf04",
    "FdLawClaim": "acae26edc3264d2fd979efc121c5a42399e283d9e30cc78c8e7df4794ed33cdb",
    "FdBasicClaim": "32fb4735c89dd4da0d0636a942fa059c0f7333b9bb96d68e986b84b8539f038f",
    "EbDClaim": "d2635b6f92bd6598be3ab2ea8d26bc8aada13b0f2614534d523bd2cb723b55b4",
    "SrcLabels": "d962d7e3c424c2f028a2346f734e64051a0990a5588322c3e58f13d786d7db38",
    "SrcClaim": "c6850c855e7eb8cfdc9cb9adaa7df7204981c35a85077f72f950df42ed9bf86f",
    "EbYClaim": "63856b177ddf914f3ba781ce990ccdf254f060cc7633cef1e45980e78bb9fc5c",
    "FdSharpClaim": "f4ca985008a81cee1e4d4f2e01adb5150ae4c30854012643f9fbd4e48350c4bf",
    "FdSharpOrderClaim": "2dba8179e8c527ec6b49859d24579bf55fa541577059cb5de9e76befcfc92fab",
    "FdPlaneClaim": "f36fcab2326bc91820a60c69827a7104093f4988ff7bfb06268987b22f9a8023",
    "HotClaim": "5c367005baa7650101679a5d7caf89c0500d4e9993c49a338f25fb6b61e616cc",
    "FdTraceGrid": "6f8376d3a45630cfdcf09a5959dba3fe87e37d76fa46558ef1193f2034bcd0f5",
    "FdTraceSpace": "e572672d1334350c4326ce1263646cc928dc81ce49cbf00136252c6bd4825b81",
    "FdTraceClaim": "3d377c5e7223986825b5b9184479c111ca4bb1da16fcbef0dc368a6c27efa70e",
    "FdTraceRealClaim": "3a69b95c5aec5df561a96eac4365701cc86f11baa673d7f19a1900dc71b33196",
    "EbCClaim": "dd74259fa44eea7a0871de41ebd18df9c26262d4bcc7e9634e9564e9c353516e",
    "FdSlabClaim": "787716d84708b9ff8714352260d69e0b91aae3ea2245528216212073de3093d1",
    "FdSlabOsClaim": "a82856b8f74f75585fedc76d04f07734aeecc680f390e89082b6608c5ad48d49",
    "FdContactData": "bfab9c357a9956a4a59eb82e9012f5df699ed802b58bd36eae093a9dbebbc771",
    "FdContactClaim": "43611ad8cce10b3965c0e5b2695ad7f43bb3491986075de906ac5d6665ab4c31",
    "EbPClaim": "26a48a5734c7c1fc2b3023541b06d69df7edbefe2f59a0a5d8de1ef06912c4f8",
    "TchClaim": "956e4a1faa02c32a0f5b45fb6d067abc418a12cd52236414ac98e3dcdc519c6b",
    "FdLetterData": "9ad3c368ad6b4aa5bf57cc68465bb17225693ca8023b67437244839efae61843",
    "FdLetterClaim": "e1d8c37b94a8a56e100dfb5fc6fa0e437f5625477b7447e80a544875c980a1ed",
    "WrdClaim": "a7def46423eed804582c8f40fa82e78ce64e6069051b0eda243ceedc63703ed9",
    "EbTClaim": "8cea1b40cc2dff8597f0bc45be792ebed22f35fd59467777e44122aa74087e12",
    "FdTwoClaim": "a3ac20ba7dfcaebd71a50cdde5d67e3456c83eb08105118f0cb8fe5f4162d4b2",
    "RateClaim": "13c72cd183c674ea975ff635c8040a105e465c44e6e7c1330e5164521dbdcfd2"
}
RESULTS = {
    "FieldReconstruction.smooth_dense": "FieldReconstruction.SmoothDenseClaim",
    "FieldReconstruction.weak_powers": "FieldReconstruction.WeakPowersClaim",
    "FieldReconstruction.complete_graph": "FieldReconstruction.CompleteGraphClaim",
    "SlabFields.slab": "SlabFields.SlabClaim",
    "SlabFields.words": "SlabFields.WordClaim",
    "SlabFields.chess": "SlabFields.ChessClaim",
    "InsertionEstimate.order": "InsertionEstimate.OrderClaim",
    "InsertionEstimate.scalar": "InsertionEstimate.ScalarClaim",
    "InsertionEstimate.field": "InsertionEstimate.FieldClaim",
    "WordEstimate.extend": "WordEstimate.ExtendClaim",
    "WordEstimate.words": "WordEstimate.WordClaim",
    "FieldReconstruction.build_field": "FieldReconstruction.BuildClaim",
    "FieldReconstruction.scalar_field": "FieldReconstruction.ScalarFieldClaim",
    "FieldReconstruction.all_orders_field": "FieldReconstruction.AllOrdersClaim",
    "FieldReconstruction.gram_contract": "FieldReconstruction.GramClaim",
    "FieldReconstruction.gram_limit": "FieldReconstruction.GramLimitClaim",
    "FieldReconstruction.entries": "FieldReconstruction.EntriesClaim",
    "FieldReconstruction.construct_kernel": "FieldReconstruction.KernelConstruction",
    "FieldReconstruction.kernel_laws": "FieldReconstruction.KernelLaws",
    "FieldReconstruction.basic_inputs": "FieldReconstruction.BasicInputs",
    "FieldReconstruction.kernel_basic": "FieldReconstruction.BasicLaws",
    "WordShift.error": "WordShift.ErrorClaim",
    "WordShift.atomic_time": "WordShift.AtomicClaim",
    "WordShift.operators": "WordShift.OperatorClaim",
    "WordShift.reflected": "WordShift.ReflectedClaim",
    "CommonFields.realize": "CommonFields.RealizeClaim",
    "CommonFields.ordered": "CommonFields.OrderedClaim",
    "SlabTransfer.power": "SlabTransfer.PowerClaim",
    "SlabTransfer.sharp": "SlabTransfer.SharpClaim",
    "SlabTransfer.thermal": "SlabTransfer.ThermalClaim",
    "FieldReconstruction.real_time_smear": "FieldReconstruction.SmearClaim",
    "FieldReconstruction.sharp_orders": "FieldReconstruction.SharpOrderClaim",
    "FieldReconstruction.sharp_field": "FieldReconstruction.SharpFieldClaim",
    "FieldReconstruction.plane_extension": "FieldReconstruction.PlaneExtension",
    "FieldReconstruction.plane_field": "FieldReconstruction.PlaneClaim",
    "CommonFields.from_heat": "CommonFields.HeatClaim",
    "FieldReconstruction.grid_control": "FieldReconstruction.GridClaim",
    "FieldReconstruction.restrict_bound": "FieldReconstruction.RestrictClaim",
    "FieldReconstruction.spatial_read": "FieldReconstruction.SpatialRead",
    "FieldReconstruction.spatial_field": "FieldReconstruction.SpatialClaim",
    "SlabCoefficients.side_bound": "SlabCoefficients.SideClaim",
    "SlabCoefficients.limit": "SlabCoefficients.LimitClaim",
    "SlabCoefficients.bound": "SlabCoefficients.BoundClaim",
    "FieldReconstruction.dyadic_grid": "FieldReconstruction.DyadicGridClaim",
    "FieldReconstruction.dyadic_field": "FieldReconstruction.DyadicFieldClaim",
    "FieldReconstruction.slab_os": "FieldReconstruction.SlabOsClaim",
    "FieldReconstruction.contact_limit": "FieldReconstruction.ContactLimitClaim",
    "FieldReconstruction.coefficient_grid": "FieldReconstruction.CoefficientGridClaim",
    "FieldReconstruction.contact_field": "FieldReconstruction.ContactClaim",
    "SlabDensity.coefficient": "SlabDensity.CoefficientClaim",
    "SlabDensity.expansion": "SlabDensity.ExpansionClaim",
    "SlabDensity.bound": "SlabDensity.BoundClaim",
    "CommonFields.contact": "CommonFields.ContactBuildClaim",
    "FieldReconstruction.letter_tests": "FieldReconstruction.LetterTests",
    "FieldReconstruction.letter_field": "FieldReconstruction.LetterClaim",
    "CommonFields.probes": "CommonFields.ProbeClaim",
    "SlabTrace.jet_limit": "SlabTrace.SideClaim",
    "SlabTrace.action": "SlabTrace.ActionClaim",
    "SlabTrace.density_limit": "SlabTrace.DensityClaim",
    "SlabTrace.identified": "SlabTrace.IdentifiedClaim",
    "FieldReconstruction.two_limit": "FieldReconstruction.RateLimitClaim",
    "FieldReconstruction.probe_bound": "FieldReconstruction.ProbeBoundClaim",
    "FieldReconstruction.two_field": "FieldReconstruction.TwoFieldClaim",
    "CommonFields.rates": "CommonFields.RatesClaim"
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
    script = PREVIOUS / "rotations.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "RateEnd", "RchEnd", SPACES, LIST, CLAIMS, RESULTS, (156, 579))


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
    print("PASS. Rebuilt 216 statement and support modules apart. The listed analytic and physical hypotheses remain explicit.")


if __name__ == "__main__":
    main()
