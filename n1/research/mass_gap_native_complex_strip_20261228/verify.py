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
MODULES = {'ActualNativePrincipalFill.lean': 4, 'NativeOverlapGradientSymbol947.lean': 4, 'NativeSmoothBandAlias947.lean': 5, 'ActualNativeComplexAlias.lean': 9, 'ActualNativeStripSeparation.lean': 10, 'ActualNativeComplexWilson.lean': 11, 'ActualNativeWilsonScaledDenominator.lean': 9, 'NativeSmoothBandRealDenom947.lean': 5, 'ActualNativeComplexCone.lean': 7, 'NativeSmoothBandAliasSum947.lean': 6, 'ActualNativeComplexAliasSum.lean': 7, 'NativeSmoothBandVector947.lean': 3, 'MagneticSpin947.lean': 11, 'MagneticDiracSpinEnergy947.lean': 3, 'MagneticGammaHermitian947.lean': 7, 'NativeOverlapSpinSymbol947.lean': 4, 'NativeSmoothBandSpin947.lean': 5, 'NativeActualSmoothBand947.lean': 3, 'NativeSmoothBandDirichlet947.lean': 4, 'NativeSmoothBandRegular947.lean': 12, 'NativeSmoothBandPrincipal947.lean': 13, 'NativeSmoothBandNonprincipal947.lean': 8, 'NativeSmoothBandFilled947.lean': 6, 'ActualNativeComplexFilled.lean': 11, 'ActualNativeComplexPeriod.lean': 10, 'ActualNativeGraphScalar.lean': 2, 'ActualNativeComplexPrincipalLocal.lean': 13}
DEPENDENCIES = {'NativeOverlapGradientSymbol947.lean': ('mass_gap_native_free_gradient_20261228', '325ffcb3e545d724ad608d89731b70af8c0f5bb5'), 'NativeSmoothBandAlias947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '130731949f907a9ac9b254660a4d5d72ecd163b3'), 'ActualNativeComplexAlias.lean': ('mass_gap_native_ap_complex_strip_20261228', 'a5b3d3889858905bc16e7571c3a4df99ed20cc43'), 'ActualNativeStripSeparation.lean': ('mass_gap_native_ap_complex_strip_20261228', 'f58ce950dddc2045bc61e73fea4410d08c20f672'), 'ActualNativeComplexWilson.lean': ('mass_gap_native_ap_complex_wilson_cone_20261228', 'f2dd49037a22712f94bbfd0b473d8c82932dc386'), 'ActualNativeWilsonScaledDenominator.lean': ('mass_gap_native_ap_complex_wilson_cone_20261228', '070d4ed5f32a580a3088abc3e28291e631613e6d'), 'NativeSmoothBandRealDenom947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '54fd5ac8c8644c788e99dc96a3cfa418b56c39a6'), 'ActualNativeComplexCone.lean': ('mass_gap_native_ap_complex_wilson_cone_20261228', 'a4c8208903477512e435b511b1e7da934cb77a39'), 'NativeSmoothBandAliasSum947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '1ec1cb43a6baad4750a0b60861aadb4721c16fe4'), 'NativeSmoothBandVector947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '75fd1af322d933c312ae8c5ba654f601e36f0ab2'), 'MagneticSpin947.lean': ('mass_gap_magnetic_reference_20261228', 'e8e3ab0a2c992b11c668557b25dcdf357856fef6'), 'MagneticDiracSpinEnergy947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8add41952a1f70ebfb641bfc036de01033a8409c'), 'MagneticGammaHermitian947.lean': ('mass_gap_magnetic_four_dimensional_20261228', '8ac5a0321092c033a0c94d0eeb1a15ac6f63b3f6'), 'NativeOverlapSpinSymbol947.lean': ('mass_gap_native_free_gradient_20261228', '2cdad533e7d7080d147c03c5380600f6ba460c38'), 'NativeSmoothBandSpin947.lean': ('mass_gap_native_smooth_band_gradient_20261228', '13b37c4c888fc843fd5d0b739263247cd33063c8'), 'NativeActualSmoothBand947.lean': ('mass_gap_native_smooth_band_gradient_20261228', 'c6a89f54001e9ddba5f9c25cd9eb72537cc31c77'), 'NativeSmoothBandDirichlet947.lean': ('mass_gap_native_smooth_band_origin_20261228', 'aa9784db3b7fee45214202d61701958fb4fb68fb'), 'NativeSmoothBandRegular947.lean': ('mass_gap_native_smooth_band_origin_20261228', 'e0e4cd158b17a3a7678116bf15ce4556a70cf443'), 'NativeSmoothBandPrincipal947.lean': ('mass_gap_native_smooth_band_origin_20261228', '4d0f5a7f8ca03b71bf406c56397d00090a2e52c9'), 'NativeSmoothBandNonprincipal947.lean': ('mass_gap_native_smooth_band_origin_20261228', '88a71d87a67caeb15ee6a7e81e43d19b74fb0efe'), 'NativeSmoothBandFilled947.lean': ('mass_gap_native_smooth_band_origin_20261228', '2da0a43842e33bdad0b1a2005d57faa620febca7')}
AUDIT_NAMESPACE = {}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")

def run(project, *args, env=None):
    proc = subprocess.run(args, cwd=project, env=env, capture_output=True, text=True, timeout=int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800")))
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
    print(f"PASS {len(all_names)-145} new trust-zero declarations plus 145 pinned dependency declarations; standard axioms only.")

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
