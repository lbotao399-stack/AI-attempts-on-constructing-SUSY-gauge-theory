"""Check actual native field and spectral energy graph on pinned Mathlib."""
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
MODULES = {'ActualFiniteBandUltralimit.lean': 9, 'ActualFiniteBandUltralimitMaps.lean': 4, 'ActualFiniteBandUltralimitCut.lean': 4, 'ActualFiniteBandUltralimitTranslation.lean': 5, 'ActualFiniteBandUltralimitStrong.lean': 6, 'ActualFiniteBandUltralimitCutCoherence.lean': 4, 'ActualFiniteBandUltralimitAuxRead.lean': 8, 'ActualFiniteBandUltralimitBoundedRead.lean': 6, 'ActualFiniteBandUltralimitRiesz.lean': 5, 'ActualFiniteBandUltralimitMeasureMass.lean': 5, 'ActualFiniteBandUltralimitMeasureFuture.lean': 7, 'ActualFiniteBandUltralimitMeasureNormalize.lean': 2, 'ActualFiniteBandUltralimitCompactSquare.lean': 2, 'ActualCompactL2Approx.lean': 1, 'ActualFiniteBandUltralimitCompactMetric.lean': 3, 'ActualCompactL2Dominated.lean': 1, 'ActualFiniteBandUltralimitBorelVector.lean': 7, 'ActualFiniteBandUltralimitBorelLinear.lean': 3, 'ActualMemLpNormSquare.lean': 1, 'ActualFiniteBandUltralimitBorelSquare.lean': 3, 'ActualCompactClip.lean': 5, 'ActualCompactL2Uniform.lean': 1, 'ActualFiniteBandUltralimitBorelRead.lean': 5, 'ActualFiniteBandUltralimitBorelAlgebra.lean': 3, 'ActualFiniteBandUltralimitBorelStar.lean': 1, 'ActualLimitFieldBlocks.lean': 4, 'ActualLimitFieldAdjoint.lean': 1, 'ActualFiniteBandUltralimitBorelContinuous.lean': 6, 'ActualFiniteBandUltralimitBorelMul.lean': 3, 'ActualFiniteBandUltralimitBorelMeasure.lean': 2, 'ActualFiniteBandUltralimitJointSpectrum.lean': 3, 'ActualFiniteBandUltralimitSpectralSandwich.lean': 11, 'ActualFiniteBandUltralimitSpectralCore.lean': 1, 'ActualFiniteBandUltralimitActualCuts.lean': 2, 'ActualRapidBandMap.lean': 4, 'ActualFiniteBandUltralimitTrueBandWindow.lean': 2, 'ActualCLMCauchy.lean': 1, 'ActualCLMLeftLimit.lean': 1, 'ActualFiniteBandUltralimitNativeCutBlocks.lean': 7, 'ActualFiniteBandUltralimitNativeField.lean': 2, 'ActualSchurFinite.lean': 1, 'ActualFiniteBandUltralimitNativeOperatorAlgebra.lean': 4, 'ActualFiniteBandUltralimitNativeWitness.lean': 1, 'ActualFiniteBandUltralimitNativeRapidField.lean': 2, 'ActualSpectralEnergyGenerator.lean': 5, 'ActualFiniteBandUltralimitNativeWindow.lean': 2, 'ActualSpectralEnergyWeightedNorm.lean': 1, 'ActualSpectralPythagoras.lean': 3, 'ActualRapidFieldGraphEnergy.lean': 1, 'ActualFiniteBandUltralimitNativeTrueRow.lean': 5, 'ActualRapidBandMapOfRows.lean': 1, 'ActualFiniteBandUltralimitNativeFromWindows.lean': 2, 'ActualDifferenceKernel.lean': 3, 'ActualRapidFieldLinearShellGraph.lean': 1, 'ActualFiniteBandUltralimitEventualBound.lean': 2, 'ActualFiniteBandUltralimitNativeEventualWindow.lean': 1, 'ActualFiniteBandUltralimitNativeTrueEventualRow.lean': 1, 'ActualFiniteBandUltralimitNativeLinearGraph.lean': 1, 'ActualFiniteBandUltralimitNativeCoreAgreement.lean': 1}
DEPENDENCIES = {'ActualFiniteBandUltralimit.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'a2eda50c0ff820fb8d3048db44f5464efa7e0a43'), 'ActualFiniteBandUltralimitMaps.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'e4acf72014a5a3fdc814674eff1766cfceae7d04'), 'ActualFiniteBandUltralimitCut.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'b11738820508dcecb914048df066e7783364cf9f'), 'ActualFiniteBandUltralimitTranslation.lean': ('mass_gap_h1_local_ultra_supplement_20261228', '67433f2151a2411c205bcc8b22ba064a31d09014'), 'ActualFiniteBandUltralimitStrong.lean': ('mass_gap_h1_local_ultra_supplement_20261228', 'f0e88b1de1be1cb7dc5b44edbf8061ae290d59ad'), 'ActualFiniteBandUltralimitCutCoherence.lean': ('mass_gap_h1_local_ultra_supplement_20261228', '357ac70df5efafacdf8b8b2f604788cfb5d64981'), 'ActualFiniteBandUltralimitAuxRead.lean': ('mass_gap_h1_borel_spectral_20261228', 'a402e232b641ad2689fe22b23992a32c6f4a1607'), 'ActualFiniteBandUltralimitBoundedRead.lean': ('mass_gap_h1_borel_spectral_20261228', '297877fcd356c1e205056d4c6efcf01a2be439c4'), 'ActualFiniteBandUltralimitRiesz.lean': ('mass_gap_h1_borel_spectral_20261228', '032932617ed755e97579e68b39122bf7951c229e'), 'ActualFiniteBandUltralimitMeasureMass.lean': ('mass_gap_h1_borel_spectral_20261228', 'ac502ce9ded66f8e7c54ba6592210f0a3f9961f0'), 'ActualFiniteBandUltralimitMeasureFuture.lean': ('mass_gap_h1_borel_spectral_20261228', '44a3a5852771ae9bdcd7222186ea1d2dacd04614'), 'ActualFiniteBandUltralimitMeasureNormalize.lean': ('mass_gap_h1_borel_spectral_20261228', '4b4edc2205e924554414a5d7f35a35baf136b7da'), 'ActualFiniteBandUltralimitCompactSquare.lean': ('mass_gap_h1_borel_spectral_20261228', 'a2c9266d1ae99e3a908b25cc97c40ee08e9f0d5c'), 'ActualCompactL2Approx.lean': ('mass_gap_h1_borel_spectral_20261228', '7ec0a9c3d04b4a9225a0ef59ce2e9af591cfe249'), 'ActualFiniteBandUltralimitCompactMetric.lean': ('mass_gap_h1_borel_spectral_20261228', '3c9089a744f220c635cbe1582f0bb891f9d70bad'), 'ActualCompactL2Dominated.lean': ('mass_gap_h1_borel_spectral_20261228', 'cde775c76b4bcc6165d5df43b87c5bcfb311d4a2'), 'ActualFiniteBandUltralimitBorelVector.lean': ('mass_gap_h1_borel_spectral_20261228', 'a00d59f988dba7e9bedf01d07449ccc6806e1d90'), 'ActualFiniteBandUltralimitBorelLinear.lean': ('mass_gap_h1_borel_spectral_20261228', '0de8c98819284b214f449caef9f19d2575534a9e'), 'ActualMemLpNormSquare.lean': ('mass_gap_h1_borel_spectral_20261228', '0f9555685f5992ec5c1394fa58a8154aaae55870'), 'ActualFiniteBandUltralimitBorelSquare.lean': ('mass_gap_h1_borel_spectral_20261228', '25a25a8cf036862be4c9376f2513e357c4444d9e'), 'ActualCompactClip.lean': ('mass_gap_h1_borel_spectral_20261228', '5172fb070a3f100cdd4615e2dee8ac52d698319c'), 'ActualCompactL2Uniform.lean': ('mass_gap_h1_borel_spectral_20261228', 'f05db5732b0199a66b513243f9baea8549f0320f'), 'ActualFiniteBandUltralimitBorelRead.lean': ('mass_gap_h1_borel_spectral_20261228', '01f245b182ed812aa0153a44d895626709eb5600'), 'ActualFiniteBandUltralimitBorelAlgebra.lean': ('mass_gap_h1_borel_spectral_20261228', '86bc9a6c0a59487bd219588174c907f1049e74d9'), 'ActualFiniteBandUltralimitBorelStar.lean': ('mass_gap_h1_borel_spectral_20261228', '721aba80e6fd821eccf3042b46b40c6f3c320080'), 'ActualLimitFieldBlocks.lean': ('mass_gap_h1_borel_spectral_20261228', '8cf6cf0b853771ceedb44566ac48db9468166768'), 'ActualLimitFieldAdjoint.lean': ('mass_gap_h1_borel_spectral_20261228', '15dd3e2dd525578ef94493337e854604c03f8622'), 'ActualFiniteBandUltralimitBorelContinuous.lean': ('mass_gap_h1_borel_spectral_20261228', 'dc77a01c81ae28e1b82b563eb1ac7368e076b8cc'), 'ActualFiniteBandUltralimitBorelMul.lean': ('mass_gap_h1_borel_spectral_20261228', '71f418459163e36c0435a80f46733f6e7590a258'), 'ActualFiniteBandUltralimitBorelMeasure.lean': ('mass_gap_h1_borel_spectral_20261228', 'e20babdb739cf80fd323279eafb954fb29b6f753'), 'ActualFiniteBandUltralimitJointSpectrum.lean': ('mass_gap_h1_borel_spectral_20261228', '68b93f2fe0a062e4adb368b75bd67ba574371d95'), 'ActualFiniteBandUltralimitSpectralSandwich.lean': ('mass_gap_h1_borel_spectral_20261228', '5a8b0c95ca526ffc3d3b33fb080a3ce9eed1e39a'), 'ActualFiniteBandUltralimitSpectralCore.lean': ('mass_gap_h1_borel_spectral_20261228', 'cc4a0a5c008103dcfd03f27dc19c50f685480f1d'), 'ActualFiniteBandUltralimitActualCuts.lean': ('mass_gap_h1_borel_spectral_20261228', '279c17a2d6c89a028236ee9effad4d5c17ce75e3'), 'ActualRapidBandMap.lean': ('mass_gap_h1_borel_spectral_20261228', '1b6478fbebd188850e3e067dfb715cee7d1a5879')}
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
    print(f"PASS {len(all_names)-138} new trust-zero declarations plus 138 pinned dependency declarations; standard axioms only.")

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
