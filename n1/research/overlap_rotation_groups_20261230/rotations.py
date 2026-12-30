"""Verify Euclidean rotation strips, spin orbits, unitary boosts and the Lorentz extension criterion."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_euclidean_energy_20261230"
SCRIPT = "eedb3354f532ecfdc5b163366f73c221d7d4a8490fa46a6df608f11d8e611159"
PINS = "4ae006604b21ff7b9fb379f95d1eeb84cad2a42803d873925afbf496aac0dcc8"
LIST = "c2c736867a608f43e26b83054f17bddc851f3f6815fe0b1bc6a11b6462dc0788"
SPACES = {
    "LapClaim": "LocalHankel",
    "LapCompress": "LocalHankel",
    "LapDivide": "LocalHankel",
    "LapEnd": "LocalHankel",
    "LapForm": "LocalHankel",
    "LapGrid": "LocalHankel",
    "LapInterior": "LocalHankel",
    "LapMesh": "LocalHankel",
    "LapPower": "LocalHankel",
    "LapRat": "LocalHankel",
    "LapSpectrum": "LocalHankel",
    "LapUniform": "LocalHankel",
    "LapZeros": "LocalHankel",
    "VirClaim": "VirtualRotation",
    "VirConj": "VirtualRotation",
    "VirDense": "VirtualRotation",
    "VirEnd": "VirtualRotation",
    "VirExists": "VirtualRotation",
    "VirGlobal": "VirtualRotation",
    "VirImaginary": "VirtualRotation",
    "VirLocal": "VirtualRotation",
    "VirOperators": "VirtualRotation",
    "VirPair": "VirtualRotation",
    "VirSteps": "VirtualRotation",
    "VirStrip": "VirtualRotation",
    "VirUnique": "VirtualRotation",
    "VirUnitary": "VirtualRotation",
    "OsSpinBase": "OsReflection",
    "OsSpinClaim": "OsReflection",
    "OsSpinCone": "OsReflection",
    "OsSpinContinuous": "OsReflection",
    "OsSpinCovariance": "OsReflection",
    "OsSpinEnd": "OsReflection",
    "OsSpinExtend": "OsReflection",
    "OsSpinForm": "OsReflection",
    "OsSpinFrame": "OsReflection",
    "OsSpinIntertwine": "OsReflection",
    "OsSpinMove": "OsReflection",
    "OsSpinTopology": "OsReflection",
    "OsFiniteAlgebra": "OsReflection",
    "OsFiniteApprox": "OsReflection",
    "OsFiniteClaim": "OsReflection",
    "OsFiniteDense": "OsReflection",
    "OsFiniteEnd": "OsReflection",
    "OsFiniteIntegral": "OsReflection",
    "OsFiniteOrbit": "OsReflection",
    "OsFiniteRead": "OsReflection",
    "OsFiniteScalar": "OsReflection",
    "OsFiniteSpace": "OsReflection",
    "OsAverageDerivative": "OsReflection",
    "OsConvolution": "OsReflection",
    "OsDeriv": "OsReflection",
    "OsGeneratorClaim": "OsReflection",
    "OsGeneratorEnd": "OsReflection",
    "OsGeneratorPowers": "OsReflection",
    "OsLine": "OsReflection",
    "OsPowers": "OsReflection",
    "OsRegularTotal": "OsReflection",
    "OsVelocity": "OsReflection",
    "TurClaim": "ConeRotation",
    "TurDense": "ConeRotation",
    "TurEnd": "ConeRotation",
    "TurFixed": "ConeRotation",
    "OsApproxReal": "OsReflection",
    "OsAvoid": "OsReflection",
    "OsBlend": "OsReflection",
    "OsColumn": "OsReflection",
    "OsColumnContinuous": "OsReflection",
    "OsColumnInverse": "OsReflection",
    "OsColumnPath": "OsReflection",
    "OsPerturb": "OsReflection",
    "OsSLHomeo": "OsReflection",
    "OsSLTopology": "OsReflection",
    "OsSimpleClaim": "OsReflection",
    "OsSimpleEnd": "OsReflection",
    "OsContinuousAction": "OsReflection",
    "OsGlobalClaim": "OsReflection",
    "OsGlobalEnd": "OsReflection",
    "OsGlobalLaw": "OsReflection",
    "OsLocalLaw": "OsReflection",
    "OsMonodromy": "OsReflection",
    "OsNeighborhood": "OsReflection",
    "OsRatio": "OsReflection",
    "OsSegment": "OsReflection",
    "OsTrack": "OsReflection",
    "OsTransport": "OsReflection",
    "OsTube": "OsReflection",
    "RchClaim": "RotationFamily",
    "RchEnd": "RotationFamily",
    "RchSpan": "RotationFamily"
}
CLAIMS = {
    "LapClaim": "d382f1b5816943e261e24ebfdb253c6b6bc6040a5743ab646c0603c4e17f5ab4",
    "VirClaim": "cfae26f55ab36b0445a0547fa9e96a9d6a2bdd7053bb1826794d7974575b5c7e",
    "OsSpinBase": "b93c418a33b42c5a948b5d05485d161cde1e302e61b74e7d759f8f870ca8efed",
    "OsSpinClaim": "7dc633c5811a9d8250c39b98d68b1b18ad155843dc59c9a71aae0e8cb283d249",
    "OsFiniteClaim": "bf2bce82c94fd9749607dadc1825f394bcbfd92dbf67dbdb60cbf851dbca41d4",
    "OsGeneratorClaim": "1c647da7d12276dbc346c1bbd46a75002b3bdd757f2fb29cd105ff65c8feba58",
    "OsGeneratorPowers": "daae83a73e9c7e75aed8e46fd88a651824ae57200426ac63915064d141921367",
    "TurClaim": "65b3c02b73ce1dfa4ddabce66d509dcbaa5e9f10103d5de484a9b06fb0d1e67b",
    "OsSimpleClaim": "ea5e74fc6f23b98199e271e4e5849781ce1e11bc96f8938506971b569e4c31ff",
    "OsGlobalClaim": "900a100646b0ed59f0ae856e36a7cda134f04423607c57176936315f28de117e",
    "RchClaim": "bb393e8cce049ea797b243119b2676d02ec2982bfc03c1e7dc341644a096273b"
}
RESULTS = {
    "LocalHankel.grid": "LocalHankel.GridClaim",
    "LocalHankel.chart": "LocalHankel.ChartClaim",
    "VirtualRotation.globalize": "VirtualRotation.SubdivisionClaim",
    "VirtualRotation.group": "VirtualRotation.GroupClaim",
    "OsReflection.spin": "OsReflection.SpinClaim",
    "OsReflection.spin_build": "OsReflection.SpinBuildClaim",
    "OsReflection.approximation": "OsReflection.ApproximationClaim",
    "OsReflection.finite_average": "OsReflection.OrbitClaim",
    "OsReflection.finite_dense": "OsReflection.FiniteClaim",
    "OsReflection.cone_finite": "OsReflection.ConeFiniteClaim",
    "OsReflection.average_derivative": "OsReflection.AverageClaim",
    "OsReflection.generator": "OsReflection.GeneratorClaim",
    "OsReflection.flow_generator": "OsReflection.FlowClaim",
    "OsReflection.orbit_powers": "OsReflection.PowersClaim",
    "OsReflection.generator_unique": "OsReflection.UniqueGeneratorClaim",
    "ConeRotation.boost": "ConeRotation.TurnClaim",
    "OsReflection.avoid_zero": "OsReflection.ApproximatePathClaim",
    "OsReflection.sl_simple": "OsReflection.SimpleClaim",
    "OsReflection.sl_topology": "OsReflection.TopologicalSLClaim",
    "OsReflection.local_product": "OsReflection.LocalCriterion",
    "OsReflection.globalize": "OsReflection.GlobalClaim",
    "OsReflection.lorentz_extension": "OsReflection.LorentzClaim",
    "RotationFamily.analytic": "RotationFamily.ConeAnalyticClaim",
    "RotationFamily.common": "RotationFamily.JointClaim"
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
    script = PREVIOUS / "reconstruction.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    return extend(base, HERE, "RchEnd", "CteEnd", SPACES, LIST, CLAIMS, RESULTS, (90, 264))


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
    print("PASS. Rebuilt 169 statement and support modules apart. The listed analytic and physical hypotheses remain explicit.")


if __name__ == "__main__":
    main()
