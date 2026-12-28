"""Check actual smooth four-dimensional magnetic reference Dirac floor on pinned Mathlib."""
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
MODULES = {'MagneticLandauFubini947.lean': 4, 'MagneticKernelProjection947.lean': 6, 'MagneticLandauFiniteFubini947.lean': 1, 'MagneticJointProjection947.lean': 2, 'MagneticBoundedKernel947.lean': 4, 'MagneticProductKernelBound947.lean': 2, 'MagneticSpin947.lean': 11, 'MagneticDiracSpinEnergy947.lean': 3, 'MagneticMixedDerivatives947.lean': 7, 'MagneticGammaHermitian947.lean': 7, 'MagneticDiracAnticommutator947.lean': 6, 'MagneticLandauResidue947.lean': 8, 'MagneticLandauFourier947.lean': 3, 'MagneticLandauUnwrappedMoments947.lean': 4, 'MagneticLandauNormIdentity947.lean': 1, 'MagneticMeasureBounds947.lean': 8, 'MagneticCrossSeam947.lean': 4, 'MagneticPhysicalSeam947.lean': 4, 'MagneticCovariantFourier947.lean': 3, 'MagneticFourierXDerivative947.lean': 1, 'MagneticSmoothResidueGraph947.lean': 3, 'MagneticLandauFourierSynthesis947.lean': 5, 'MagneticTheta947.lean': 7, 'MagneticGroundFrame947.lean': 10, 'MagneticSectionHilbert947.lean': 14, 'MagneticGroundProjection947.lean': 5, 'MagneticGroundDerivatives947.lean': 5, 'MagneticLandauGap947.lean': 4, 'MagneticLandauWeakKernel947.lean': 4, 'MagneticLandauCore947.lean': 10, 'MagneticSmoothWeakPairing947.lean': 3, 'MagneticLandauAdjointDecay947.lean': 2, 'MagneticTwoPlaneGap947.lean': 2, 'MagneticProjectedPlane947.lean': 9, 'MagneticGreen947.lean': 6, 'MagneticProductFrame947.lean': 5, 'MagneticCoverDescent947.lean': 6, 'MagneticDiracIntegralEnergy947.lean': 1, 'MagneticCoverCov947.lean': 6, 'MagneticRectangleGreen947.lean': 2, 'MagneticSliceDerivatives947.lean': 6, 'MagneticProjectedKernel947.lean': 2, 'MagneticCoverGreen947.lean': 4, 'MagneticDiracGreen947.lean': 8, 'MagneticPhysicalEnergy947.lean': 1, 'MagneticRealPlaneFloor947.lean': 3, 'MagneticJointPlaneFloor947.lean': 6, 'MagneticPhysicalScalarSlices947.lean': 5, 'MagneticSpinComponentEnergy947.lean': 9, 'MagneticTensorKernel947.lean': 2, 'MagneticPhysicalProductFloor947.lean': 4, 'MagneticNegativeFlux947.lean': 7, 'MagneticNegativeProductFloor947.lean': 4}
DEPENDENCIES = {'MagneticLandauFubini947.lean': ('mass_gap_magnetic_weak_core_20261228', '266e33260101ce8f9e5e19c35b4d1172e92e1015'), 'MagneticLandauFiniteFubini947.lean': ('mass_gap_magnetic_two_plane_20261228', 'f469a4fa727a7990fe7947990dc37b1195a70aac'), 'MagneticSpin947.lean': ('mass_gap_magnetic_reference_20261228', 'e8e3ab0a2c992b11c668557b25dcdf357856fef6'), 'MagneticLandauResidue947.lean': ('mass_gap_magnetic_landau_20261228', '4e5ecab1f4ff4f11116dec7c5c4d6bf6020d530b'), 'MagneticLandauFourier947.lean': ('mass_gap_magnetic_landau_20261228', '193445e1b13ac5965920dbb01f06319335b59c23'), 'MagneticLandauUnwrappedMoments947.lean': ('mass_gap_magnetic_two_plane_20261228', 'c330cdcbfa23458924962c3a381770d62b8d0bb6'), 'MagneticLandauNormIdentity947.lean': ('mass_gap_magnetic_two_plane_20261228', '2a63ead5eeea5ec39dc196c20aa16483c101a08e'), 'MagneticCovariantFourier947.lean': ('mass_gap_magnetic_two_plane_20261228', 'b8bc3720cd3322ac789a26d8c7260a21ba054ef9'), 'MagneticFourierXDerivative947.lean': ('mass_gap_magnetic_landau_20261228', '9b5c052aeb0ba765013c3a40ee4dfb3a037b8f4d'), 'MagneticSmoothResidueGraph947.lean': ('mass_gap_magnetic_two_plane_20261228', '12809015e10b3e07f79502dedd1a8d0315b87480'), 'MagneticLandauFourierSynthesis947.lean': ('mass_gap_magnetic_theta_20261228', '3857ac9865d5ec7be7174a89e5244af29ada8406'), 'MagneticTheta947.lean': ('mass_gap_magnetic_theta_20261228', 'f428482e1bcb5c2ca69d3044eb193daabaf04418'), 'MagneticLandauGap947.lean': ('mass_gap_magnetic_landau_20261228', '0d940fddfbc07453398ec8145183cc88d1876c23'), 'MagneticLandauWeakKernel947.lean': ('mass_gap_magnetic_weak_core_20261228', '7f547c5a5c32384174a50348fd6e96244dee1197'), 'MagneticLandauCore947.lean': ('mass_gap_magnetic_weak_core_20261228', '4433cdf6712304cc3f653bed7084df6c5f2c5cfb'), 'MagneticSmoothWeakPairing947.lean': ('mass_gap_magnetic_two_plane_20261228', '61571bd271d1a753fe04aa384d2636ad5cf3a59d'), 'MagneticLandauAdjointDecay947.lean': ('mass_gap_magnetic_weak_core_20261228', 'f5c46c82ed809311429280601b1fe72e5c0f6d18'), 'MagneticTwoPlaneGap947.lean': ('mass_gap_magnetic_two_plane_20261228', '3fd93d651b424ac442cf6fe948904614da45b135')}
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
    print(f"PASS {len(all_names)-76} new trust-zero declarations plus 76 pinned dependency declarations; standard axioms only.")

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
