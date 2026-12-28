"""Check actual native finite source support on pinned Mathlib."""
import argparse
import json
import os
import shutil
import tempfile
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent / "mass_gap_formal_20261227"
REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {'NativePTransitions947.lean': 17, 'NativePConnection947Binding.lean': 10, 'NativeChartPartition947.lean': 9, 'NativeGridCells947.lean': 8, 'NativeGridStep947.lean': 8, 'NativeGridShift947.lean': 5, 'NativeGridShiftEnergy947.lean': 3, 'NativeGridIntegerShift947.lean': 5, 'NativeGridTranslation947.lean': 2, 'NativeGridPeriodicLp947.lean': 6, 'NativeGridTranslationBound947.lean': 3, 'MagneticMixedDerivatives947.lean': 7, 'MagneticCoverDescent947.lean': 6, 'MagneticLandauResidue947.lean': 8, 'MagneticLandauFourier947.lean': 3, 'MagneticLandauUnwrappedMoments947.lean': 4, 'MagneticLandauNormIdentity947.lean': 1, 'NativeGridHaar947.lean': 3, 'MagneticCovariantFourier947.lean': 3, 'MagneticNeutralCircle947.lean': 1, 'MagneticNeutralInterval947.lean': 3, 'MagneticLandauFubini947.lean': 4, 'MagneticKernelProjection947.lean': 6, 'MagneticLandauFiniteFubini947.lean': 1, 'MagneticJointProjection947.lean': 2, 'MagneticBoundedKernel947.lean': 4, 'MagneticProductKernelBound947.lean': 2, 'MagneticTensorKernel947.lean': 2, 'NeutralProductMean947.lean': 9, 'MagneticMeasureBounds947.lean': 8, 'MagneticFourierXDerivative947.lean': 1, 'MagneticSmoothResidueGraph947.lean': 3, 'MagneticNeutralRectangle947.lean': 3, 'NativeGridPeriodicInvariance947.lean': 2, 'NativeGridMultiShift947.lean': 11, 'NativeChartProduct947.lean': 5, 'NativeChartLip947.lean': 6, 'NativeChartSample947.lean': 8, 'MagneticSpin947.lean': 11, 'MagneticDiracSpinEnergy947.lean': 3, 'MagneticGammaHermitian947.lean': 7, 'MagneticDiracAnticommutator947.lean': 6, 'MagneticCrossSeam947.lean': 4, 'MagneticPhysicalSeam947.lean': 4, 'NativeMagneticChart947.lean': 12, 'NativeMagneticChartSmooth947.lean': 5, 'NativeMagneticChartCoeff947.lean': 7, 'NativeGridSmoothSampling947.lean': 4, 'MagneticLandauFourierSynthesis947.lean': 5, 'MagneticTheta947.lean': 7, 'MagneticThetaJointDiff947.lean': 12, 'MagneticGroundFrame947.lean': 10, 'MagneticSectionHilbert947.lean': 14, 'MagneticGroundProjection947.lean': 5, 'MagneticGroundDerivatives947.lean': 5, 'MagneticLandauGap947.lean': 4, 'MagneticLandauWeakKernel947.lean': 4, 'MagneticLandauCore947.lean': 10, 'MagneticSmoothWeakPairing947.lean': 3, 'MagneticLandauAdjointDecay947.lean': 2, 'MagneticTwoPlaneGap947.lean': 2, 'MagneticProjectedPlane947.lean': 9, 'MagneticProductFrame947.lean': 5, 'MagneticProjectedKernel947.lean': 2, 'MagneticRealPlaneFloor947.lean': 3, 'MagneticJointPlaneFloor947.lean': 6, 'MagneticCoverCov947.lean': 6, 'MagneticSliceDerivatives947.lean': 6, 'MagneticGreen947.lean': 6, 'MagneticRectangleGreen947.lean': 2, 'MagneticCoverGreen947.lean': 4, 'MagneticDiracGreen947.lean': 8, 'MagneticPhysicalScalarSlices947.lean': 5, 'MagneticDiracIntegralEnergy947.lean': 1, 'MagneticPhysicalEnergy947.lean': 1, 'MagneticSpinComponentEnergy947.lean': 9, 'MagneticPhysicalProductFloor947.lean': 4, 'MagneticGroundCover947.lean': 7, 'MagneticGroundNull947.lean': 10, 'MagneticNegativeFlux947.lean': 7, 'MagneticNegativeProductFloor947.lean': 4, 'MagneticGroundFrameActual947.lean': 12, 'NativeGridReferenceGram947.lean': 3, 'NativeGridChargedGram947.lean': 4, 'NativeMagneticNeutralLift947.lean': 12, 'MagneticNeutralEnergy947.lean': 6, 'MagneticNeutralPhysicalSlot947.lean': 1, 'MagneticNeutralPhysicalFloor947.lean': 4, 'NativeMagneticUnperturbedOpposite947.lean': 7, 'NativeMagneticGroundReaders947.lean': 2, 'NativeMagneticPerturbBound947.lean': 5}
DEPENDENCIES = {'NativePTransitions947.lean': ('mass_gap_native_p_alternative_20261228', '9e0d414ed5e7fd025e0eef771f72e594f644a264'), 'NativeChartPartition947.lean': ('mass_gap_native_chart_hessian_20261228', 'fb565b264d12e68cac31425207d3883d715deb38'), 'NativeGridCells947.lean': ('mass_gap_magnetic_smooth_grid_20261228', 'a95f5e0e6f6e2a608627d49838533836017ef67c'), 'NativeGridStep947.lean': ('mass_gap_magnetic_smooth_grid_20261228', '52767aaecb2238b9d59b4ac02bf74ea147f17891'), 'NativeGridShift947.lean': ('mass_gap_magnetic_grid_mollification_20261228', '9b4288ea444d77c3f09249223d4ef07871ce70cf'), 'NativeGridShiftEnergy947.lean': ('mass_gap_magnetic_grid_mollification_20261228', 'e850d1d9f28fa2dee7f5b1456299032ec2a4594d'), 'NativeGridIntegerShift947.lean': ('mass_gap_magnetic_grid_mollification_20261228', '228030b42d3a8f47bf7f88024c74a897001d7a65'), 'NativeGridTranslation947.lean': ('mass_gap_magnetic_grid_mollification_20261228', 'd6e7c57b0a82c35e28d14a0d3f40f79a93433294'), 'NativeGridPeriodicLp947.lean': ('mass_gap_magnetic_grid_mollification_20261228', '734c2d512f1bc18efae78a25cfa05de5f3e25d4d'), 'NativeGridTranslationBound947.lean': ('mass_gap_magnetic_grid_mollification_20261228', '82c2d653eb206252e524911011bc1e0dd2f56ae3'), 'MagneticMixedDerivatives947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '86a3c5ff1c636e4cd614019ceabec9e76af17b13'), 'MagneticCoverDescent947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'b8656a1d3be1eaee3f943f303a428e1404fb89f6'), 'MagneticLandauResidue947.lean': ('mass_gap_magnetic_landau_20261228', '4e5ecab1f4ff4f11116dec7c5c4d6bf6020d530b'), 'MagneticLandauFourier947.lean': ('mass_gap_magnetic_landau_20261228', '193445e1b13ac5965920dbb01f06319335b59c23'), 'MagneticLandauUnwrappedMoments947.lean': ('mass_gap_magnetic_two_plane_20261228', 'c330cdcbfa23458924962c3a381770d62b8d0bb6'), 'MagneticLandauNormIdentity947.lean': ('mass_gap_magnetic_two_plane_20261228', '2a63ead5eeea5ec39dc196c20aa16483c101a08e'), 'NativeGridHaar947.lean': ('mass_gap_magnetic_smooth_grid_20261228', 'acaf2d5d39d18ce1c9b75b8d0a30dd26bd673f38'), 'MagneticCovariantFourier947.lean': ('mass_gap_magnetic_two_plane_20261228', 'b8bc3720cd3322ac789a26d8c7260a21ba054ef9'), 'MagneticNeutralCircle947.lean': ('mass_gap_magnetic_smooth_grid_20261228', '0999a42d7369e9d01ca615fc4bb1e8bd7c4d52c8'), 'MagneticNeutralInterval947.lean': ('mass_gap_magnetic_smooth_grid_20261228', 'e72a3f2940960f50984c5bd44d0cb74b958c25be'), 'MagneticLandauFubini947.lean': ('mass_gap_magnetic_weak_core_20261228', '266e33260101ce8f9e5e19c35b4d1172e92e1015'), 'MagneticKernelProjection947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '80a736c5c470358a1ce5e19cfa85eaabeb815d59'), 'MagneticLandauFiniteFubini947.lean': ('mass_gap_magnetic_two_plane_20261228', 'f469a4fa727a7990fe7947990dc37b1195a70aac'), 'MagneticJointProjection947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '6865b57002ff7be76a37918b76d669f4a849ebff'), 'MagneticBoundedKernel947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'b3688b89afb8fc7a6f680459f56d6a44f64643ed'), 'MagneticProductKernelBound947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'ae6df6b1ad6da183878aef31dd37ea86898b2053'), 'MagneticTensorKernel947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '03e52a6ca94647740ffb0c1cd4c2c8a0cb5201d1'), 'NeutralProductMean947.lean': ('mass_gap_magnetic_smooth_grid_20261228', 'b988438c1a433eb25e69dc6b77fcb09b096b2cb2'), 'MagneticMeasureBounds947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '43fdad5e1fba2bb74cc0fe99e8d299fc982991ff'), 'MagneticFourierXDerivative947.lean': ('mass_gap_magnetic_landau_20261228', '9b5c052aeb0ba765013c3a40ee4dfb3a037b8f4d'), 'MagneticSmoothResidueGraph947.lean': ('mass_gap_magnetic_two_plane_20261228', '12809015e10b3e07f79502dedd1a8d0315b87480'), 'MagneticNeutralRectangle947.lean': ('mass_gap_magnetic_neutral_full_20261228', '0111a137dc5bb562c9f959ece1e863ad1257e261'), 'NativeGridPeriodicInvariance947.lean': ('mass_gap_magnetic_grid_mollification_20261228', 'ae171f6075deb9e4321e9c4c6910eea253e2a52f'), 'NativeGridMultiShift947.lean': ('mass_gap_magnetic_grid_mollification_20261228', '19993b4210349fdc539d55843d7ba526d0d9865b'), 'NativeChartProduct947.lean': ('mass_gap_native_chart_hessian_20261228', 'ee70e706e8e0d8ae90b76452b29d4866ec3a2038'), 'NativeChartLip947.lean': ('mass_gap_native_chart_hessian_20261228', 'c2682751e2c7f9312e59c9b88e03e5ac962eb408'), 'NativeChartSample947.lean': ('mass_gap_native_chart_hessian_20261228', '15058f9f1077926df6c9ea01e4d871624422f9b0'), 'MagneticSpin947.lean': ('mass_gap_magnetic_reference_20261228', 'e8e3ab0a2c992b11c668557b25dcdf357856fef6'), 'MagneticDiracSpinEnergy947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8add41952a1f70ebfb641bfc036de01033a8409c'), 'MagneticGammaHermitian947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8ac5a0321092c033a0c94d0eeb1a15ac6f63b3f6'), 'MagneticDiracAnticommutator947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '0ee1ae2bd0201b6f1c5ba894d21db5e7d00e7bcf'), 'MagneticCrossSeam947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '1d42b258e73c0daa12b9a41285d0695f0584b434'), 'MagneticPhysicalSeam947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'e403c105893f9df3eba3977c0254c5f71d797a83'), 'NativeMagneticChart947.lean': ('mass_gap_native_magnetic_taylor_20261228', 'a0b2dc5b7465ee768125ef57aaa4a09c6a470d4e'), 'NativeMagneticChartSmooth947.lean': ('mass_gap_native_magnetic_taylor_20261228', '80aa46c8ff8e409abf1724881a803c8071c8b3b1'), 'NativeGridSmoothSampling947.lean': ('mass_gap_magnetic_smooth_grid_20261228', '4e228209b7248655bea2254571e6dc0042459503'), 'MagneticLandauFourierSynthesis947.lean': ('mass_gap_magnetic_theta_20261228', '3857ac9865d5ec7be7174a89e5244af29ada8406'), 'MagneticTheta947.lean': ('mass_gap_magnetic_theta_20261228', 'f428482e1bcb5c2ca69d3044eb193daabaf04418'), 'MagneticThetaJointDiff947.lean': ('mass_gap_magnetic_smooth_grid_20261228', '1fa0a2ff09ce0082af02f70bb2fda2b7bd8ca2f4'), 'MagneticGroundFrame947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '99e1512e1590b5a4a0dcd3ed23a8c7a5c03ff7c9'), 'MagneticSectionHilbert947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '5dea1a8b94ea23e0d0293ffab543cbf02da3db7d'), 'MagneticGroundProjection947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '10dd798ec7ce46f8b4965b42fda00781aa9a2e79'), 'MagneticGroundDerivatives947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'b13b0453043875dc8da7e7ed9913e7daffd5db54'), 'MagneticLandauGap947.lean': ('mass_gap_magnetic_landau_20261228', '0d940fddfbc07453398ec8145183cc88d1876c23'), 'MagneticLandauWeakKernel947.lean': ('mass_gap_magnetic_weak_core_20261228', '7f547c5a5c32384174a50348fd6e96244dee1197'), 'MagneticLandauCore947.lean': ('mass_gap_magnetic_weak_core_20261228', '4433cdf6712304cc3f653bed7084df6c5f2c5cfb'), 'MagneticSmoothWeakPairing947.lean': ('mass_gap_magnetic_two_plane_20261228', '61571bd271d1a753fe04aa384d2636ad5cf3a59d'), 'MagneticLandauAdjointDecay947.lean': ('mass_gap_magnetic_weak_core_20261228', 'f5c46c82ed809311429280601b1fe72e5c0f6d18'), 'MagneticTwoPlaneGap947.lean': ('mass_gap_magnetic_two_plane_20261228', '3fd93d651b424ac442cf6fe948904614da45b135'), 'MagneticProjectedPlane947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '099ac9fc6a38b23e184b386a1536876b8f7d1d29'), 'MagneticProductFrame947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'c76d78b0ebe598bdc718a499cff07f78e750e883'), 'MagneticProjectedKernel947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'c66ab2f69ca32ed67fcdfbf036d4997cfc480364'), 'MagneticRealPlaneFloor947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8a59216fe9898ddafd1417966756a3e54cac7ebf'), 'MagneticJointPlaneFloor947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8634c22426aa623e39f6af9ab445742f929ab98d'), 'MagneticCoverCov947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'c9cf4105cd5f6a0e3291a0b824a4e39552e08571'), 'MagneticSliceDerivatives947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'dddbcfff993e3a04c5031e7bafdb2b4f83c2359e'), 'MagneticGreen947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'db1fefdcd4829d6ca99fb39c20d7ad51f3c4242a'), 'MagneticRectangleGreen947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8ca65e36265fe28b7b6ca447b2a54d409e00e8c0'), 'MagneticCoverGreen947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'cd75a0c5bb92e302d6dfd3d70108af5a353ee87a'), 'MagneticDiracGreen947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '22765f6548f184af9c5e3d114f460106ff3a6bbd'), 'MagneticPhysicalScalarSlices947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'f8c36c5442eb0dd1ebe197679f6273a2e48cdeae'), 'MagneticDiracIntegralEnergy947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8f1d6865506098df7a60a2ec49b3295b47193979'), 'MagneticPhysicalEnergy947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'af466eae6647bd344b4c533f8fb2f881c8266061'), 'MagneticSpinComponentEnergy947.lean': ('mass_gap_magnetic_four_dimensional_20261228', 'cae430ed17fba1b4e797c2ef89adf1e0a87b8e4a'), 'MagneticPhysicalProductFloor947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '77581c654ff037d65efbfdd4b6e1bf4ef028b7ec'), 'MagneticGroundCover947.lean': ('mass_gap_magnetic_smooth_grid_20261228', '9d80bc804b0f4a8b3bcd6f273253a023c0f9c8da'), 'MagneticGroundNull947.lean': ('mass_gap_magnetic_smooth_grid_20261228', 'e9c68a36eb2fedbf4163bc1466936a652024f20b'), 'MagneticNegativeFlux947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '07ec6bcf3e87b9d0edaf21ebbe36b173b76115a7'), 'MagneticNegativeProductFloor947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '197cfc14a6f783c51e78ade396f30c674941bd54'), 'MagneticGroundFrameActual947.lean': ('mass_gap_magnetic_smooth_grid_20261228', '632687ccea707e56020f8b8e4016130a0e8cd9f0'), 'NativeGridReferenceGram947.lean': ('mass_gap_magnetic_neutral_full_20261228', '4813bc8a2702bf0669927e9f4f2b292d6f8da149'), 'NativeGridChargedGram947.lean': ('mass_gap_magnetic_neutral_full_20261228', 'b489726084b80e61117e73fe0e4920370ff77b66'), 'NativeMagneticNeutralLift947.lean': ('mass_gap_native_p_alternative_20261228', '30c5280fe2be78cd1b88d45969ef10e19b414e90'), 'MagneticNeutralEnergy947.lean': ('mass_gap_magnetic_neutral_full_20261228', 'b3ebe2eeabae8cbcaa3de3c47688263df783b3eb'), 'MagneticNeutralPhysicalSlot947.lean': ('mass_gap_magnetic_neutral_full_20261228', '0363640953ae805b3decca7b6f154c09e3d88d70'), 'MagneticNeutralPhysicalFloor947.lean': ('mass_gap_magnetic_neutral_full_20261228', 'f1cc895c086f2e1b0a9cac05b3eaccde44c355d5')}
AUDIT_NAMESPACE = {}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")

def run(project, *args, env=None):
    proc = subprocess.run(args, cwd=project, env=env, capture_output=True, text=True, timeout=480)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=DEFAULT)
    parser.add_argument("--research-root", type=Path, default=HERE.parent)
    project = parser.parse_args().project.resolve()
    version = run(project, "lean", "--version")
    if "version 4.19.0," not in version:
        raise ValueError(version)
    manifest = json.loads((project / "lake-manifest.json").read_text())
    pins = manifest["packages"]
    if [p["rev"] for p in pins if p["name"] == "mathlib"] != [REV]:
        raise ValueError("Mathlib pin")
    for p in pins:
        got = run(project, "git", "-C", str(project / ".lake/packages" / p["name"]), "rev-parse", "HEAD")
        if got != p["rev"]:
            raise ValueError(f"Unpinned dependency: {p['name']}")
    all_names = set()
    with tempfile.TemporaryDirectory(prefix="xu-ultra-") as scratch:
        overlay = Path(scratch)
        namespace = overlay / "XuGap"
        namespace.mkdir()
        donor = project / ".lake/build/lib/lean/XuGap"
        if not donor.is_dir():
            raise ValueError("Build the pinned donor modules first.")
        for obj in donor.glob("*.olean"):
            (namespace / obj.name).symlink_to(obj.resolve())
        env = dict(os.environ, LEAN_PATH=str(overlay) + os.pathsep + run(project, "lake", "env", "printenv", "LEAN_PATH"))
        all_names = replay(project, overlay, namespace, env, parser.parse_args().research_root.resolve())
    print(f"PASS {len(all_names)-468} new trust-zero declarations plus 468 pinned dependency declarations; standard axioms only.")

def replay(project, overlay, namespace, env, root):
    all_names = set()
    for name, count in MODULES.items():
        path = HERE / name
        if name in DEPENDENCIES:
            folder, pin = DEPENDENCIES[name]
            path = root / folder / name
            if run(project, "git", "hash-object", str(path)) != pin:
                raise ValueError(f"Dependency pin mismatch: {name}")
        code = path.read_text()
        # These modules contain no admitted proofs or extra trust mechanisms.
        stripped = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", stripped):
            raise ValueError(f"Forbidden token: {name}")
        expected = set(re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", code))
        if name in AUDIT_NAMESPACE:
            prefix = AUDIT_NAMESPACE[name]
            if not re.search(r"(?m)^namespace " + re.escape(prefix) + r"\s*$", code):
                raise ValueError(f"Changed audit namespace: {name}")
            expected = {prefix + "." + decl if "." not in decl else decl for decl in expected}
        theorems = {d.rsplit(".", 1)[-1] for d in re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w'.]+)\b", stripped)}
        declarations = {d.rsplit(".", 1)[-1] for d in re.findall(r"(?m)^\s*(?:noncomputable\s+)?(?:theorem|lemma|def)\s+([\w'.]+)\b", stripped)}
        expected_suffixes = {d.rsplit(".", 1)[-1] for d in expected}
        if len(expected) != count or not theorems <= expected_suffixes <= declarations:
            raise ValueError(f"Missing explicit audit: {name}")
        actual = set()
        source = namespace / name
        shutil.copyfile(path, source)
        output = run(project, "lean", "-j1", "--trust=0", "-R", str(overlay), "-o", str(source.with_suffix(".olean")), str(source), env=env)
        for line in re.sub(r"\n[ \t]+", " ", output).splitlines():
            match = AUDIT.fullmatch(line)
            if match is None:
                raise ValueError(f"Unexpected compiler output: {line}")
            decl, axioms = match.groups()
            used = set(axioms.split(", ")) if axioms else set()
            if not used <= ALLOWED or decl in actual:
                raise ValueError(f"Invalid axiom audit: {line}")
            actual.add(decl)
        if actual != expected or actual & all_names:
            raise ValueError(f"Declaration audit differs: {name}")
        all_names |= actual
        print(f"{name}: {len(actual)} declarations checked")
    return all_names

if __name__ == "__main__":
    main()
