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
MODULES = {'ActualMagneticGroupedDefect.lean': 4, 'ActualMagneticTransportedConvolution.lean': 6, 'ActualNativeSupportedKernel.lean': 2, 'NativeFourier947.lean': 8, 'NativeFourierParseval947.lean': 3, 'NativeOverlapGradientSymbol947.lean': 4, 'NativeFourierGradient947.lean': 6, 'NativeFourierInverse947.lean': 2, 'NativeSmoothBandAlias947.lean': 5, 'NativeSmoothBandRealDenom947.lean': 5, 'NativeSmoothBandAliasSum947.lean': 6, 'NativeSmoothBandVector947.lean': 3, 'MagneticSpin947.lean': 11, 'MagneticDiracSpinEnergy947.lean': 3, 'MagneticGammaHermitian947.lean': 7, 'NativeOverlapSpinSymbol947.lean': 4, 'NativeSmoothBandSpin947.lean': 5, 'NativeActualSmoothBand947.lean': 3, 'NativeSmoothBandGradient947.lean': 5, 'ActualNativeSobolev.lean': 3, 'ActualNativeInverseSum.lean': 12, 'ActualNativeUniformSup.lean': 1, 'ActualNativeLocalization.lean': 4, 'NativeSchurRowCol947.lean': 1, 'ActualNativeCommutator.lean': 1, 'ActualNativePatchComparison.lean': 4, 'ActualNativeSupLocalization.lean': 1, 'ActualNativePairSlots.lean': 2}
DEPENDENCIES = {'ActualMagneticGroupedDefect.lean': ('mass_gap_native_path_defect_20261228', '42428af0e64c9bfda98e533ee33d115422124b38'), 'ActualMagneticTransportedConvolution.lean': ('mass_gap_native_strip_convolution_20261228', '365b8068f69842e5268344fdb014e5f6afcde8e7'), 'NativeFourier947.lean': ('mass_gap_native_free_gradient_20261228', 'f287d82a6ba1d36a00761e8719f53fbabd1fe355'), 'NativeFourierParseval947.lean': ('mass_gap_native_free_gradient_20261228', '66d329ec1ccf8180e23afb4f8e65a4dfb268adcc'), 'NativeOverlapGradientSymbol947.lean': ('mass_gap_native_free_gradient_20261228', '325ffcb3e545d724ad608d89731b70af8c0f5bb5'), 'NativeFourierGradient947.lean': ('mass_gap_native_free_gradient_20261228', 'e82247efa229d32c17a02b200577ab816cb0e02e'), 'NativeFourierInverse947.lean': ('mass_gap_native_free_gradient_20261228', '3e679beacee8b095e2b5d01a65f090945c092897'), 'NativeSmoothBandAlias947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '130731949f907a9ac9b254660a4d5d72ecd163b3'), 'NativeSmoothBandRealDenom947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '54fd5ac8c8644c788e99dc96a3cfa418b56c39a6'), 'NativeSmoothBandAliasSum947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '1ec1cb43a6baad4750a0b60861aadb4721c16fe4'), 'NativeSmoothBandVector947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '75fd1af322d933c312ae8c5ba654f601e36f0ab2'), 'MagneticSpin947.lean': ('mass_gap_magnetic_reference_20261228', 'e8e3ab0a2c992b11c668557b25dcdf357856fef6'), 'MagneticDiracSpinEnergy947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8add41952a1f70ebfb641bfc036de01033a8409c'), 'MagneticGammaHermitian947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8ac5a0321092c033a0c94d0eeb1a15ac6f63b3f6'), 'NativeOverlapSpinSymbol947.lean': ('mass_gap_native_free_gradient_20261228', '2cdad533e7d7080d147c03c5380600f6ba460c38'), 'NativeSmoothBandSpin947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '13b37c4c888fc843fd5d0b739263247cd33063c8'), 'NativeActualSmoothBand947.lean': ('mass_gap_native_smooth_band_gradient_20261228', 'c6a89f54001e9ddba5f9c25cd9eb72537cc31c77'), 'NativeSmoothBandGradient947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '5982a80a3d7495c5865372e8d8c4ef48994fd3df'), 'ActualNativeLocalization.lean': ('mass_gap_native_ims_localization_20261228', '73a8085f6ae4779619afed9c659b2fec85d9ddee'), 'NativeSchurRowCol947.lean': ('mass_gap_native_free_gradient_20261228', '16c4d22555c56e8a62bf6b73dc71529bd39bc3a0'), 'ActualNativeCommutator.lean': ('mass_gap_native_ims_localization_20261228', 'dcfa37141ed66defdd308c59bbfbe3dcd8f1e606'), 'ActualNativePatchComparison.lean': ('mass_gap_native_ims_localization_20261228', 'c48762c97304650353f48d82370ca3391717af44')}
AUDIT_NAMESPACE = {'ActualNativeSupportedKernel.lean': 'XuGap.ActualNativeSupportedKernel', 'ActualNativeSobolev.lean': 'XuGap.ActualNativeSobolev', 'ActualNativeInverseSum.lean': 'XuGap.ActualNativeInverseSum', 'ActualNativeUniformSup.lean': 'XuGap.ActualNativeUniformSup', 'ActualNativeLocalization.lean': 'XuGap.ActualNativeLocalization', 'ActualNativeCommutator.lean': 'XuGap.ActualNativeCommutator', 'ActualNativePatchComparison.lean': 'XuGap.ActualNativePatchComparison', 'ActualNativeSupLocalization.lean': 'XuGap.ActualNativeSupLocalization', 'ActualNativePairSlots.lean': 'XuGap.ActualNativePairSlots'}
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
    print(f"PASS {len(all_names)-100} new trust-zero declarations plus 100 pinned dependency declarations; standard axioms only.")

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
