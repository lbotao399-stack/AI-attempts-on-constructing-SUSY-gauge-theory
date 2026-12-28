"""Check actual completed-Hilbert Borel spectral readings and field core on pinned Mathlib."""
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
MODULES = {'ActualFiniteBandUltralimit.lean': 9, 'ActualFiniteBandUltralimitMaps.lean': 4, 'ActualFiniteBandUltralimitCut.lean': 4, 'ActualFiniteBandUltralimitTranslation.lean': 5, 'ActualFiniteBandUltralimitStrong.lean': 6, 'ActualFiniteBandUltralimitCutCoherence.lean': 4, 'ActualFiniteBandUltralimitAuxRead.lean': 8, 'ActualFiniteBandUltralimitBoundedRead.lean': 6, 'ActualFiniteBandUltralimitRiesz.lean': 5, 'ActualFiniteBandUltralimitMeasureMass.lean': 5, 'ActualFiniteBandUltralimitMeasureFuture.lean': 7, 'ActualFiniteBandUltralimitMeasureNormalize.lean': 2, 'ActualFiniteBandUltralimitCompactSquare.lean': 2, 'ActualCompactL2Approx.lean': 1, 'ActualFiniteBandUltralimitCompactMetric.lean': 3, 'ActualCompactL2Dominated.lean': 1, 'ActualFiniteBandUltralimitBorelVector.lean': 7, 'ActualFiniteBandUltralimitBorelLinear.lean': 3, 'ActualMemLpNormSquare.lean': 1, 'ActualFiniteBandUltralimitBorelSquare.lean': 3, 'ActualCompactClip.lean': 5, 'ActualCompactL2Uniform.lean': 1, 'ActualFiniteBandUltralimitBorelRead.lean': 5, 'ActualFiniteBandUltralimitBorelAlgebra.lean': 3, 'ActualFiniteBandUltralimitBorelStar.lean': 1, 'ActualLimitFieldBlocks.lean': 4, 'ActualLimitFieldAdjoint.lean': 1, 'ActualFiniteBandUltralimitBorelContinuous.lean': 6, 'ActualFiniteBandUltralimitBorelMul.lean': 3, 'ActualFiniteBandUltralimitBorelMeasure.lean': 2, 'ActualFiniteBandUltralimitJointSpectrum.lean': 3, 'ActualFiniteBandUltralimitSpectralSandwich.lean': 11, 'ActualFiniteBandUltralimitSpectralCore.lean': 1, 'ActualFiniteBandUltralimitActualCuts.lean': 2, 'ActualRapidBandMap.lean': 4}
DEPENDENCIES = {'ActualFiniteBandUltralimit.lean': 'a2eda50c0ff820fb8d3048db44f5464efa7e0a43', 'ActualFiniteBandUltralimitMaps.lean': 'e4acf72014a5a3fdc814674eff1766cfceae7d04', 'ActualFiniteBandUltralimitCut.lean': 'b11738820508dcecb914048df066e7783364cf9f', 'ActualFiniteBandUltralimitTranslation.lean': '67433f2151a2411c205bcc8b22ba064a31d09014', 'ActualFiniteBandUltralimitStrong.lean': 'f0e88b1de1be1cb7dc5b44edbf8061ae290d59ad', 'ActualFiniteBandUltralimitCutCoherence.lean': '357ac70df5efafacdf8b8b2f604788cfb5d64981'}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")

def run(project, *args, env=None):
    proc = subprocess.run(args, cwd=project, env=env, capture_output=True, text=True, timeout=480)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=DEFAULT)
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
        all_names = replay(project, overlay, namespace, env)
    print(f"PASS {len(all_names)-32} new trust-zero declarations plus 32 previous dependency declarations; standard axioms only.")

def replay(project, overlay, namespace, env):
    all_names = set()
    for name, count in MODULES.items():
        path = HERE / name
        if name in DEPENDENCIES:
            path = HERE.parent / "mass_gap_h1_local_ultra_supplement_20261228" / name
            if run(project, "git", "hash-object", str(path)) != DEPENDENCIES[name]:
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
