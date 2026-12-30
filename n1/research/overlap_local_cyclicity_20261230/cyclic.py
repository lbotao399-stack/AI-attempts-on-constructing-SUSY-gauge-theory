"""Verify cyclicity and all five seed laws from reflected Euclidean probes and norm approximations."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_word_fields_20261230"
SCRIPT = "41215b6f68fc56c750c04077694a45ece4ec9e7a2469b2e7b9e50103a6dcaa35"
PINS = "05ebd2b36e6467ccceb35e06983309457b54b6cff6a32d13ee69635fb6582202"
LIST = "c390b1909259babeee926d896042427853df0e729107bc6dd04ef2b1c4c6fc81"
SPACES = {
    "EbGClaim": "SlabGluing",
    "EbGEnd": "SlabGluing",
    "EbGGlue": "SlabGluing",
    "EbGPositive": "SlabGluing",
    "EbGRates": "SlabGluing",
    "EbGWord": "SlabGluing",
    "FdConeClaim": "FieldReconstruction",
    "FdConeEnd": "FieldReconstruction",
    "FdConeIntegral": "FieldReconstruction",
    "FdConePoint": "FieldReconstruction",
    "FdConeShrink": "FieldReconstruction",
    "FdConeSpan": "FieldReconstruction",
    "FdConeTests": "FieldReconstruction",
    "FdGapBoxes": "FieldReconstruction",
    "FdGapClaim": "FieldReconstruction",
    "FdGapCover": "FieldReconstruction",
    "FdGapEnd": "FieldReconstruction",
    "FdGapFinite": "FieldReconstruction",
    "FdGapMembers": "FieldReconstruction",
    "FdGapTarget": "FieldReconstruction",
    "FdLayerBound": "FieldReconstruction",
    "FdLayerClaim": "FieldReconstruction",
    "FdLayerColumns": "FieldReconstruction",
    "FdLayerEnd": "FieldReconstruction",
    "FdLayerExtend": "FieldReconstruction",
    "FdLayerHeat": "FieldReconstruction",
    "FdLayerInterior": "FieldReconstruction",
    "FdLayerLimit": "FieldReconstruction",
    "FdLayerLinear": "FieldReconstruction",
    "FdLayerPair": "FieldReconstruction",
    "FdLayerSharp": "FieldReconstruction",
    "FdLayerSpan": "FieldReconstruction",
    "FdLayerStep": "FieldReconstruction",
    "FdLayerTarget": "FieldReconstruction",
    "FdMassCell": "FieldReconstruction",
    "FdMassClaim": "FieldReconstruction",
    "FdMassEnd": "FieldReconstruction",
    "FdMassEntry": "FieldReconstruction",
    "FdMassNorm": "FieldReconstruction",
    "FdMassPower": "FieldReconstruction",
    "FdMassSlice": "FieldReconstruction",
    "FdMassSteps": "FieldReconstruction",
    "FdMassTime": "FieldReconstruction",
    "FdMassTransfer": "FieldReconstruction",
    "FdRegBound": "FieldReconstruction",
    "FdRegClaim": "FieldReconstruction",
    "FdRegContinuity": "FieldReconstruction",
    "FdRegEnd": "FieldReconstruction",
    "FdRegIterated": "FieldReconstruction",
    "FdRegLocal": "FieldReconstruction",
    "FdRegMode": "FieldReconstruction",
    "FdRegRead": "FieldReconstruction",
    "FdRegSmear": "FieldReconstruction",
    "FdRegVectors": "FieldReconstruction",
    "SifClaim": "CommonFields",
    "SifCyclic": "CommonFields",
    "SifRecover": "CommonFields",
    "TenClaim": "CommonFields",
    "TenEnd": "CommonFields",
    "ToVAClaim": "SharpCyclic",
    "ToVAHeat": "SharpCyclic",
    "ToVATime": "SharpCyclic",
    "ToVAZero": "SharpCyclic",
    "ToVGClaim": "GapWords",
    "ToVGEnd": "GapWords",
    "ToVGFirst": "GapWords",
    "ToVGShift": "GapWords",
    "ToVJClaim": "GapWords",
    "ToVJEnd": "GapWords",
    "ToVJPositive": "GapWords",
    "ToVJPulse": "GapWords",
    "ToVJRaw": "GapWords",
    "ToVJShift": "GapWords",
    "ToVJTensor": "GapWords",
    "ToVWClaim": "SharpCyclic",
    "ToVWEnd": "SharpCyclic",
    "ToVWGap": "SharpCyclic",
    "ToVWRiesz": "SharpCyclic",
    "ToVXClaim": "GapWords",
    "ToVXEnd": "GapWords",
    "ToVXLimit": "GapWords",
    "ToVXMove": "GapWords",
    "ToVXSwap": "GapWords"
}
CLAIMS = {
    "FdMassClaim": "1073ab27ad2800ce8b9fdcedf2ac06541c599ab6678adb8cca13a1195202946e",
    "EbGClaim": "3aeacc8fb3d56294cda4371e0963a3ec64c020c36b113906a9dffac6458f6b78",
    "ToVAClaim": "e65982e8f2b350fd0e71fdc31144a47c62c295c151d3f1b69ab0fd597859f16e",
    "ToVWClaim": "961fbac75c8bbe5d12cdfabf744f88ba123baf966d0ec8d47be800aacb95bbb9",
    "FdLayerClaim": "ccc675701c9f7af5959bcd18198ccf3f4f764c9637d6f7e74083cbc7e1c23c09",
    "FdLayerTarget": "7f18c2e6b64b404e36395b1615c74594d15d346d6bdabe1082d19d6943c8b57c",
    "FdConeClaim": "63a9cddf34bc44abd971bf731054da2fe21aa0dfeacd9a0a6499cc0ccdd0c953",
    "ToVGClaim": "44beb8bdc6a67bce80bd6ce82bd2fbfddf0415e0302213c933d48d9fe3af5e4f",
    "ToVXClaim": "179079311c6b1f121f7a25a93478028d6df588cbf882b689bdcabd09e153c61d",
    "FdGapClaim": "533e448c7fd46ae019b297e1e9749f316e8d3f44f1bdd3eb03a948debda8fa08",
    "FdGapTarget": "50099b9c4799c26df6cffc5c7ce353090817652cf51288d5312fd28985b9cfcf",
    "ToVJClaim": "75bef19e6394e906a97cdfd0c6695ff3729a795fb946f1ddb184ef43fc8c8800",
    "FdRegClaim": "2b91664415d6912ab601e3afca93c1b69b9638cfb41647ab6b53b442cb80c7b4",
    "SifClaim": "4c72b267c417c6c9aa62582d362531a95a91144852dfda4de9779d1958ddaa02",
    "TenClaim": "1c93b3a510d6604e06baefaf0c4bd7173928b6cc65c671ea9032b03c55017393"
}
RESULTS = {
    "FieldReconstruction.integrated_slice": "FieldReconstruction.SliceClaim",
    "FieldReconstruction.precise_order": "FieldReconstruction.PreciseClaim",
    "FieldReconstruction.exact_mass": "FieldReconstruction.MassClaim",
    "SlabGluing.glue": "SlabGluing.GlueClaim",
    "SlabGluing.positive": "SlabGluing.PositiveClaim",
    "SlabGluing.reflected": "SlabGluing.ReflectedClaim",
    "SharpCyclic.trace_zero": "SharpCyclic.TraceClaim",
    "SharpCyclic.heat_orth": "SharpCyclic.HeatOrthClaim",
    "SharpCyclic.orth_dense": "SharpCyclic.OrthDenseClaim",
    "SharpCyclic.sandwich": "SharpCyclic.SandwichClaim",
    "SharpCyclic.increase": "SharpCyclic.IncreaseClaim",
    "SharpCyclic.hull_operator": "SharpCyclic.HullClaim",
    "FieldReconstruction.ordered_integral": "FieldReconstruction.LayerIntegralClaim",
    "FieldReconstruction.layer_member": "FieldReconstruction.LayerClaim",
    "FieldReconstruction.ordered_members": "FieldReconstruction.OrderedClaim",
    "FieldReconstruction.raw_members": "FieldReconstruction.RawOrderedClaim",
    "FieldReconstruction.ordered_total": "FieldReconstruction.OrderedTotalClaim",
    "FieldReconstruction.cone_from_tests": "FieldReconstruction.ConeFromTestsClaim",
    "FieldReconstruction.cone_member": "FieldReconstruction.ConeMemberClaim",
    "FieldReconstruction.cone_total": "FieldReconstruction.ConeTotalClaim",
    "GapWords.peel": "GapWords.PeelClaim",
    "GapWords.split_column": "GapWords.SplitClaim",
    "GapWords.ordered_probes": "GapWords.OrderedProbeClaim",
    "FieldReconstruction.replacement": "FieldReconstruction.ReplacesClaim",
    "FieldReconstruction.cone_letters": "FieldReconstruction.ConeLettersClaim",
    "FieldReconstruction.finite_letters": "FieldReconstruction.FiniteLetterClaim",
    "FieldReconstruction.gap_total": "FieldReconstruction.GapTotalClaim",
    "FieldReconstruction.gap_cover": "FieldReconstruction.GapCoverClaim",
    "FieldReconstruction.gap_build": "FieldReconstruction.GapBuildClaim",
    "GapWords.positive_probes": "GapWords.PositiveClaim",
    "GapWords.tensor": "GapWords.TensorClaim",
    "GapWords.single": "GapWords.SingleClaim",
    "FieldReconstruction.regular_points": "FieldReconstruction.RegularPointClaim",
    "FieldReconstruction.regular_letters": "FieldReconstruction.RegularLettersClaim",
    "CommonFields.cyclic_fields": "CommonFields.CyclicClaim",
    "CommonFields.tensor_fields": "CommonFields.TensorClaim"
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
    script = PREVIOUS / "fields.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "TenEnd", "RateEnd", SPACES, LIST, CLAIMS, RESULTS, (83, 248))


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
    print("PASS. Rebuilt 231 statement and support modules apart. The listed analytic and physical hypotheses remain explicit.")


if __name__ == "__main__":
    main()
