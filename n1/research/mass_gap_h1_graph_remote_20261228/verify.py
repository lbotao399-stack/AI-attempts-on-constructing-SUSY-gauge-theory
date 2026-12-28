"""Check actual closed graph effect, all positive resolvents and remote stability on pinned Mathlib."""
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
MODULES = {'ActualFiniteBandUltralimit.lean': 9, 'ActualFiniteBandUltralimitMaps.lean': 4, 'ActualFiniteBandUltralimitCut.lean': 4, 'ActualFiniteBandUltralimitTranslation.lean': 5, 'ActualFiniteBandUltralimitStrong.lean': 6, 'ActualFiniteBandUltralimitCutCoherence.lean': 4, 'ActualFiniteBandUltralimitAuxRead.lean': 8, 'ActualFiniteBandUltralimitBoundedRead.lean': 6, 'ActualFiniteBandUltralimitRiesz.lean': 5, 'ActualFiniteBandUltralimitMeasureMass.lean': 5, 'ActualFiniteBandUltralimitMeasureFuture.lean': 7, 'ActualFiniteBandUltralimitMeasureNormalize.lean': 2, 'ActualFiniteBandUltralimitCompactSquare.lean': 2, 'ActualCompactL2Approx.lean': 1, 'ActualFiniteBandUltralimitCompactMetric.lean': 3, 'ActualCompactL2Dominated.lean': 1, 'ActualFiniteBandUltralimitBorelVector.lean': 7, 'ActualFiniteBandUltralimitBorelLinear.lean': 3, 'ActualMemLpNormSquare.lean': 1, 'ActualFiniteBandUltralimitBorelSquare.lean': 3, 'ActualCompactClip.lean': 5, 'ActualCompactL2Uniform.lean': 1, 'ActualFiniteBandUltralimitBorelRead.lean': 5, 'ActualFiniteBandUltralimitBorelAlgebra.lean': 3, 'ActualFiniteBandUltralimitBorelStar.lean': 1, 'ActualLimitFieldBlocks.lean': 4, 'ActualLimitFieldAdjoint.lean': 1, 'ActualFiniteBandUltralimitBorelContinuous.lean': 6, 'ActualFiniteBandUltralimitBorelMul.lean': 3, 'ActualFiniteBandUltralimitBorelMeasure.lean': 2, 'ActualFiniteBandUltralimitJointSpectrum.lean': 3, 'ActualFiniteBandUltralimitSpectralSandwich.lean': 11, 'ActualFiniteBandUltralimitSpectralCore.lean': 1, 'ActualFiniteBandUltralimitActualCuts.lean': 2, 'ActualRapidBandMap.lean': 4, 'ActualFiniteBandUltralimitTrueBandWindow.lean': 2, 'ActualCLMCauchy.lean': 1, 'ActualCLMLeftLimit.lean': 1, 'ActualFiniteBandUltralimitNativeCutBlocks.lean': 7, 'ActualFiniteBandUltralimitNativeField.lean': 2, 'ActualSchurFinite.lean': 1, 'ActualFiniteBandUltralimitNativeOperatorAlgebra.lean': 4, 'ActualFiniteBandUltralimitNativeWitness.lean': 1, 'ActualFiniteBandUltralimitNativeRapidField.lean': 2, 'ActualSpectralEnergyGenerator.lean': 5, 'ActualFiniteBandUltralimitNativeWindow.lean': 2, 'ActualSpectralEnergyWeightedNorm.lean': 1, 'ActualSpectralPythagoras.lean': 3, 'ActualRapidFieldGraphEnergy.lean': 1, 'ActualFiniteBandUltralimitNativeTrueRow.lean': 5, 'ActualRapidBandMapOfRows.lean': 1, 'ActualFiniteBandUltralimitNativeFromWindows.lean': 2, 'ActualDifferenceKernel.lean': 3, 'ActualRapidFieldLinearShellGraph.lean': 1, 'ActualFiniteBandUltralimitEventualBound.lean': 2, 'ActualFiniteBandUltralimitNativeEventualWindow.lean': 1, 'ActualFiniteBandUltralimitNativeTrueEventualRow.lean': 1, 'ActualFiniteBandUltralimitNativeLinearGraph.lean': 1, 'ActualFiniteBandUltralimitNativeCoreAgreement.lean': 1, 'ActualSpectralPowerCore.lean': 6, 'ActualRapidFieldSmoothGraph.lean': 2, 'ActualSpectralPlateauField.lean': 6, 'ActualSpectralPlateauMoment.lean': 4, 'ActualFiniteBandUltralimitNativePlateauProduct.lean': 4, 'ActualFiniteBandUltralimitNativePlateauMatrix.lean': 1, 'ActualUltralimitScalarCompare.lean': 2, 'ActualFiniteBandUltralimitNativeMoment.lean': 4, 'ActualRapidFieldCompositePlateau.lean': 5, 'ActualFiniteBandUltralimitNativeProductBlock.lean': 5, 'ActualFiniteBandUltralimitNativeProductLimit.lean': 1, 'ActualFiniteBandUltralimitNativeLocality.lean': 1, 'ActualOriginalNativeBlocks.lean': 2, 'ActualFiniteBandUltralimitNativeTimeCore.lean': 2, 'ActualTimeCoreExtension.lean': 1, 'ActualFiniteBandUltralimitNativeTime.lean': 1, 'ActualTimeFamilyRegular.lean': 1, 'ActualFiniteBandUltralimitNativeTimeFamily.lean': 1, 'ActualSpectralGraphTail.lean': 7, 'ActualFieldGraphEffect.lean': 6, 'ActualDoublePowerCore.lean': 7, 'ActualDoubleEnergyRegular.lean': 3, 'ActualGraphEffectResolvent.lean': 2, 'ActualDoubleRemote.lean': 4, 'ActualGraphRemotePreserves.lean': 2, 'ActualCoreResolventAllPositive.lean': 2, 'ActualGraphEffectRemoteStable.lean': 1, 'ActualEnergyTranslationGenerator.lean': 2, 'ActualAverageGraphStable.lean': 1}
DEPENDENCIES = {'ActualFiniteBandUltralimit.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'a2eda50c0ff820fb8d3048db44f5464efa7e0a43'), 'ActualFiniteBandUltralimitMaps.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'e4acf72014a5a3fdc814674eff1766cfceae7d04'), 'ActualFiniteBandUltralimitCut.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'b11738820508dcecb914048df066e7783364cf9f'), 'ActualFiniteBandUltralimitTranslation.lean': ('mass_gap_h1_local_ultra_supplement_20261228', '67433f2151a2411c205bcc8b22ba064a31d09014'), 'ActualFiniteBandUltralimitStrong.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'f0e88b1de1be1cb7dc5b44edbf8061ae290d59ad'), 'ActualFiniteBandUltralimitCutCoherence.lean': ('mass_gap_h1_local_ultra_supplement_20261228', '357ac70df5efafacdf8b8b2f604788cfb5d64981'), 'ActualFiniteBandUltralimitAuxRead.lean': ('mass_gap_h1_borel_spectral_20261228', 'a402e232b641ad2689fe22b23992a32c6f4a1607'), 'ActualFiniteBandUltralimitBoundedRead.lean': ('mass_gap_h1_borel_spectral_20261228', '297877fcd356c1e205056d4c6efcf01a2be439c4'), 'ActualFiniteBandUltralimitRiesz.lean': ('mass_gap_h1_borel_spectral_20261228', '032932617ed755e97579e68b39122bf7951c229e'), 'ActualFiniteBandUltralimitMeasureMass.lean': ('mass_gap_h1_borel_spectral_20261228', 'ac502ce9ded66f8e7c54ba6592210f0a3f9961f0'), 'ActualFiniteBandUltralimitMeasureFuture.lean': ('mass_gap_h1_borel_spectral_20261228', '44a3a5852771ae9bdcd7222186ea1d2dacd04614'), 'ActualFiniteBandUltralimitMeasureNormalize.lean': ('mass_gap_h1_borel_spectral_20261228', '4b4edc2205e924554414a5d7f35a35baf136b7da'), 'ActualFiniteBandUltralimitCompactSquare.lean': ('mass_gap_h1_borel_spectral_20261228', 'a2c9266d1ae99e3a908b25cc97c40ee08e9f0d5c'), 'ActualCompactL2Approx.lean': ('mass_gap_h1_borel_spectral_20261228', '7ec0a9c3d04b4a9225a0ef59ce2e9af591cfe249'), 'ActualFiniteBandUltralimitCompactMetric.lean': ('mass_gap_h1_borel_spectral_20261228', '3c9089a744f220c635cbe1582f0bb891f9d70bad'), 'ActualCompactL2Dominated.lean': ('mass_gap_h1_borel_spectral_20261228', 'cde775c76b4bcc6165d5df43b87c5bcfb311d4a2'), 'ActualFiniteBandUltralimitBorelVector.lean': ('mass_gap_h1_borel_spectral_20261228', 'a00d59f988dba7e9bedf01d07449ccc6806e1d90'), 'ActualFiniteBandUltralimitBorelLinear.lean': ('mass_gap_h1_borel_spectral_20261228', '0de8c98819284b214f449caef9f19d2575534a9e'), 'ActualMemLpNormSquare.lean': ('mass_gap_h1_borel_spectral_20261228', '0f9555685f5992ec5c1394fa58a8154aaae55870'), 'ActualFiniteBandUltralimitBorelSquare.lean': ('mass_gap_h1_borel_spectral_20261228', '25a25a8cf036862be4c9376f2513e357c4444d9e'), 'ActualCompactClip.lean': ('mass_gap_h1_borel_spectral_20261228', '5172fb070a3f100cdd4615e2dee8ac52d698319c'), 'ActualCompactL2Uniform.lean': ('mass_gap_h1_borel_spectral_20261228', 'f05db5732b0199a66b513243f9baea8549f0320f'), 'ActualFiniteBandUltralimitBorelRead.lean': ('mass_gap_h1_borel_spectral_20261228', '01f245b182ed812aa0153a44d895626709eb5600'), 'ActualFiniteBandUltralimitBorelAlgebra.lean': ('mass_gap_h1_borel_spectral_20261228', '86bc9a6c0a59487bd219588174c907f1049e74d9'), 'ActualFiniteBandUltralimitBorelStar.lean': ('mass_gap_h1_borel_spectral_20261228', '721aba80e6fd821eccf3042b46b40c6f3c320080'), 'ActualLimitFieldBlocks.lean': ('mass_gap_h1_borel_spectral_20261228', '8cf6cf0b853771ceedb44566ac48db9468166768'), 'ActualLimitFieldAdjoint.lean': ('mass_gap_h1_borel_spectral_20261228', '15dd3e2dd525578ef94493337e854604c03f8622'), 'ActualFiniteBandUltralimitBorelContinuous.lean': ('mass_gap_h1_borel_spectral_20261228', 'dc77a01c81ae28e1b82b563eb1ac7368e076b8cc'), 'ActualFiniteBandUltralimitBorelMul.lean': ('mass_gap_h1_borel_spectral_20261228', '71f418459163e36c0435a80f46733f6e7590a258'), 'ActualFiniteBandUltralimitBorelMeasure.lean': ('mass_gap_h1_borel_spectral_20261228', 'e20babdb739cf80fd323279eafb954fb29b6f753'), 'ActualFiniteBandUltralimitJointSpectrum.lean': ('mass_gap_h1_borel_spectral_20261228', '68b93f2fe0a062e4adb368b75bd67ba574371d95'), 'ActualFiniteBandUltralimitSpectralSandwich.lean': ('mass_gap_h1_borel_spectral_20261228', '5a8b0c95ca526ffc3d3b33fb080a3ce9eed1e39a'), 'ActualFiniteBandUltralimitSpectralCore.lean': ('mass_gap_h1_borel_spectral_20261228', 'cc4a0a5c008103dcfd03f27dc19c50f685480f1d'), 'ActualFiniteBandUltralimitActualCuts.lean': ('mass_gap_h1_borel_spectral_20261228', '279c17a2d6c89a028236ee9effad4d5c17ce75e3'), 'ActualRapidBandMap.lean': ('mass_gap_h1_borel_spectral_20261228', '1b6478fbebd188850e3e067dfb715cee7d1a5879'), 'ActualFiniteBandUltralimitTrueBandWindow.lean': ('mass_gap_h1_native_field_energy_20261228', '110ce52ad5449e70e34ed7d4757217238916d413'), 'ActualCLMCauchy.lean': ('mass_gap_h1_native_field_energy_20261228', 'c741812d7f1e3a4d72a248b60e465d06ec5f7f1c'), 'ActualCLMLeftLimit.lean': ('mass_gap_h1_native_field_energy_20261228', 'bcadb8c574c09935c6da3dbc924c34e1228a4a96'), 'ActualFiniteBandUltralimitNativeCutBlocks.lean': ('mass_gap_h1_native_field_energy_20261228', '11a9e184013841f24913ea8398695217afeb96a6'), 'ActualFiniteBandUltralimitNativeField.lean': ('mass_gap_h1_native_field_energy_20261228', 'e70ea72bab2f2eb43b474aff4423a7f66c925814'), 'ActualSchurFinite.lean': ('mass_gap_h1_native_field_energy_20261228', 'b2ee77fa7f892c9713da84132a9060d04b593050'), 'ActualFiniteBandUltralimitNativeOperatorAlgebra.lean': ('mass_gap_h1_native_field_energy_20261228', '81d7e82a1d117c4e0de16eccb8a5645a82b430ea'), 'ActualFiniteBandUltralimitNativeWitness.lean': ('mass_gap_h1_native_field_energy_20261228', '9df55b050ed4cc48f2151e11431cf08306ba4720'), 'ActualFiniteBandUltralimitNativeRapidField.lean': ('mass_gap_h1_native_field_energy_20261228', '3d04958470a1358745360b1f080b373fcd492700'), 'ActualSpectralEnergyGenerator.lean': ('mass_gap_h1_native_field_energy_20261228', '8131262a1cf7fc68e4e7b4f284932dd344328501'), 'ActualFiniteBandUltralimitNativeWindow.lean': ('mass_gap_h1_native_field_energy_20261228', 'e4360b0d76487508532734e8c21130d9701b717c'), 'ActualSpectralEnergyWeightedNorm.lean': ('mass_gap_h1_native_field_energy_20261228', 'bfca443f26e0c5fad4df6ca9ffe9df0f06c4f821'), 'ActualSpectralPythagoras.lean': ('mass_gap_h1_native_field_energy_20261228', '480d090d168fdaa99018b7d56236d1f4a6df1e67'), 'ActualRapidFieldGraphEnergy.lean': ('mass_gap_h1_native_field_energy_20261228', '33caa0bd4dbd63ff441edbaeb9b3cba14de69380'), 'ActualFiniteBandUltralimitNativeTrueRow.lean': ('mass_gap_h1_native_field_energy_20261228', '66097c3dad02705326956fcc38d6aca32f3d5fb3'), 'ActualRapidBandMapOfRows.lean': ('mass_gap_h1_native_field_energy_20261228', '37a7cac4cfb9fec0b9390e2c5b4b82159b034e2c'), 'ActualFiniteBandUltralimitNativeFromWindows.lean': ('mass_gap_h1_native_field_energy_20261228', '0eeda1a97303f3dd215a040bca02eaee21def3de'), 'ActualDifferenceKernel.lean': ('mass_gap_h1_native_field_energy_20261228', 'cc39adf736e3b20b569e165574bb4016e81bf771'), 'ActualRapidFieldLinearShellGraph.lean': ('mass_gap_h1_native_field_energy_20261228', '656f5c51cd333c6494173a6b17ee84b9cff7a02f'), 'ActualFiniteBandUltralimitEventualBound.lean': ('mass_gap_h1_native_field_energy_20261228', 'ae42a9859b100b368340e98b7ad7de405a4a9c3e'), 'ActualFiniteBandUltralimitNativeEventualWindow.lean': ('mass_gap_h1_native_field_energy_20261228', '48dd8a65ef8467266034a4cbe957f8bec1175f8a'), 'ActualFiniteBandUltralimitNativeTrueEventualRow.lean': ('mass_gap_h1_native_field_energy_20261228', '791b67dfde9f9943c28b9366e517a09e03b61498'), 'ActualFiniteBandUltralimitNativeLinearGraph.lean': ('mass_gap_h1_native_field_energy_20261228', 'c54964efb019719cbcec10f95ae985de8f9d8c5a'), 'ActualFiniteBandUltralimitNativeCoreAgreement.lean': ('mass_gap_h1_native_field_energy_20261228', 'f9dad949b94ea4df2ad544f3177034828dac8657'), 'ActualSpectralPowerCore.lean': ('mass_gap_h1_native_plateau_20261228', 'eac93e5f7336f3dc65b5be3a02806de7d5c65c35'), 'ActualRapidFieldSmoothGraph.lean': ('mass_gap_h1_native_plateau_20261228', 'b6080b09af5934d14c1f4cd2ed84329bb3c04ad0'), 'ActualSpectralPlateauField.lean': ('mass_gap_h1_native_plateau_20261228', '302dc139ad6f638ae01df86914185fbb3b45fb10'), 'ActualSpectralPlateauMoment.lean': ('mass_gap_h1_native_plateau_20261228', 'e928e48e58757983f397e6a62b03977cafb0b90c'), 'ActualFiniteBandUltralimitNativePlateauProduct.lean': ('mass_gap_h1_native_plateau_20261228', 'e50b56b1e72769c5a1a159eb701ee1681e4d4b2b'), 'ActualFiniteBandUltralimitNativePlateauMatrix.lean': ('mass_gap_h1_native_plateau_20261228', '3664243b65ecf0a0c1203df3883e9cba721db34f'), 'ActualUltralimitScalarCompare.lean': ('mass_gap_h1_native_plateau_20261228', '58b05cbdb3cfd9ae9b1c0d9d6cef0bc9b704edd5'), 'ActualFiniteBandUltralimitNativeMoment.lean': ('mass_gap_h1_native_plateau_20261228', 'b6d184d92f3e23b635d335286b75a1408b155dff'), 'ActualRapidFieldCompositePlateau.lean': ('mass_gap_h1_native_plateau_20261228', '8c71401d937afcd594399a0eea493daf65f62ac3'), 'ActualFiniteBandUltralimitNativeProductBlock.lean': ('mass_gap_h1_native_plateau_20261228', 'acda0153f18b04b24155188856907977abcec023'), 'ActualFiniteBandUltralimitNativeProductLimit.lean': ('mass_gap_h1_native_plateau_20261228', '2dd5cbcb7b8e12c03f86d65b202c4d8c3e87252d'), 'ActualFiniteBandUltralimitNativeLocality.lean': ('mass_gap_h1_native_plateau_20261228', '5efba94d0826d3af96b7764d578c1c7362630006'), 'ActualOriginalNativeBlocks.lean': ('mass_gap_h1_native_time_20261228', '1b8a3ab28ea6f67de531841c0404726aad16a71b'), 'ActualFiniteBandUltralimitNativeTimeCore.lean': ('mass_gap_h1_native_time_20261228', 'acb2069e3c4514dd52e70306cc55d7e0fe4ca626'), 'ActualTimeCoreExtension.lean': ('mass_gap_h1_native_time_20261228', '5dabaa58bcd4994d33c13e975949f6325842604c'), 'ActualFiniteBandUltralimitNativeTime.lean': ('mass_gap_h1_native_time_20261228', '99ba3d9bf1a8070ef3da4e92b5a066a1692bb035'), 'ActualTimeFamilyRegular.lean': ('mass_gap_h1_native_time_20261228', '432c640ad7e89509a6ed62eda16bc84b679c4361'), 'ActualFiniteBandUltralimitNativeTimeFamily.lean': ('mass_gap_h1_native_time_20261228', '227d7a4b0edb5dc829494c4a5ae44bef1dba578c'), 'ActualSpectralGraphTail.lean': ('mass_gap_h1_native_time_20261228', '9c3e6d7e39e3fef1f1117bbffceaa2a1c988beec')}
DONOR_PINS = {'GraphApprox.lean': '2bcc2e3cd251d7d7ffed72ddc0b7e27be8a52ec2', 'GraphScale.lean': 'f397952e9e3a92aa4ffa76a08448852d48f782fc', 'GraphCutoff.lean': '53e66e39d3a1587288ada8c6fb39b87db557c81b', 'GraphInverse.lean': 'ca552af7c8aa2cd41c57fa26d62f412d61c0e1c6', 'GraphResolvent.lean': '6baeff56ea038d2559895b59dcc49053a8761b3b', 'FourGenerators.lean': '49668279a6ebd5782f31db477ce097c7a163906d', 'AverageOperator.lean': 'db22800518e94d3a90a2349152777d26ec6f2794', 'AffiliatedScale.lean': 'a6475661074c91f9d69103b126a8fca56be33e21'}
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
    for n, pin in DONOR_PINS.items():
        require_path = project / "XuGap" / n
        if run(project, "git", "hash-object", str(require_path)) != pin:
            raise ValueError("Original donor source pin mismatch: " + n)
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
    print(f"PASS {len(all_names)-245} new trust-zero declarations plus 245 pinned dependency declarations; standard axioms only.")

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
