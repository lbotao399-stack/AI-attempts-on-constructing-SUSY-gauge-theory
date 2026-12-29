#!/usr/bin/env python3
"""Fresh serial replay of the actual U01/U02, spectral and source proofs."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
ROOT = RESEARCH.parents[1]
BASE = "c1a25f45a8171aa6b684b414a522be67e27e27d5"
FINITE = RESEARCH / "mass_gap_u02_finite_measure_20261228"
DEFAULT = RESEARCH / "mass_gap_formal_20261227"
LIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
SEA = RESEARCH / "mass_gap_d01_vanishing_sea_mass_20261229"
RESIDUAL = RESEARCH / "mass_gap_d01_common_residual_trajectory_20261229"
EXTRAS = {
    "mass_gap_u02_original_denominator_20261228": (
        "ActualU2GWAlgebra ActualU2GaugeMass ActualU2SpinReality "
        "ActualU2PfaffianCongruence ActualU2PfaffianBinomial ActualU2AdmittedSkew"),
    "mass_gap_d01_actual_low_height_variation_20261228": (
        "ActualD01NativeInverse ActualD01SpectralProjection ActualD01SpectralCharge"),
    "mass_gap_u1_post_map140_actual_sources_20261229/XuGap": "ActualU1ResidualStageDec30",
}
LOCAL = ("SeaVariation SeaPairs SeaRecursion SeaHistory SeaSpectrum SeaEndpoints SeaStage "
         "SeaContact SeaSharp SeaNorm SeaEnergy SeaTickets SeaBound SeaCentered SeaWindow "
         "SeaOpposite SeaMoment SeaLimit SeaTelescoping SeaIncidence SeaPhysical SeaFlags "
         "SeaEnvelope SeaChoice").split()
INPUTS = [
    *(SEA / f"{f}.md" for f in "start source analytic columns paths sharp selection".split()),
    *(RESIDUAL / f"{f}.md" for f in "chirality limits trajectory incidences D01_COMMON_SCOPE_RECEIPT".split()),
    RESIDUAL / "scientific_comment_1628.json",
    RESEARCH / "mass_gap_h1_u1_progress_20261228/rubric.json",
    RESEARCH / "mass_gap_d01_global_observer_joint_low_review_dec29" /
    "U07-U09-frozen-scope-hold-half-global-observer-and-joint-low-dec28.md",
    HERE.parent / "overlap_window_contacts_dec28.md",
    HERE.parent / "overlap_window_diagonal_dec28.md",
    ROOT / "n1/milestones/spectral_sources_1_11.md",
    ROOT / "n1/milestones/ledger.json",
]
IMPORT = re.compile(r"^import ([\w.]+)$", re.M)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def original(path):
    name = path.relative_to(ROOT).as_posix()
    data = subprocess.check_output(["git", "show", f"{BASE}:{name}"], cwd=ROOT)
    require(data == path.read_bytes(), f"Input differs from {BASE}: {name}")
    return data


def sources():
    original(FINITE / "verify.py")
    checker = runpy.run_path(str(FINITE / "verify.py"))
    old = checker["read_inputs"]()
    modules = {"XuGap." + Path(name).stem: pair for name, pair in old.items()}
    seen = {name for _, names in modules.values() for name in names}
    require((len(modules), len(seen)) == (115, 751), "U01/U02 scope")
    audit = runpy.run_path(str(checker["PRIOR"] / "verify.py"))["audit_names"]
    for path in INPUTS:
        original(path)

    def add(module, code):
        text = code.decode()
        for dependency in IMPORT.findall(text):
            require(dependency.startswith("Mathlib.") or dependency in modules,
                    f"Unexpected dependency {dependency} in {module}")
        if module in ("Pairing", "Heights", "Assembly"):
            # Parse the fully qualified report names within the donor namespace.
            text = text.replace("#print axioms Overlap.SeaMass.", "#print axioms ")
        names = audit(text)
        require(bool(names) and not seen.intersection(names) and module not in modules, module)
        seen.update(names)
        modules[module] = code, names

    for folder, group in EXTRAS.items():
        for name in group.split():
            add("XuGap." + name, original(RESEARCH / folder / (name + ".lean")))
    for name in ["Pairing", "Heights", "Assembly"]:
        add(name, original(SEA / (name + ".lean")))
    require((len(modules), len(seen)) == (128, 854), "Additional donor scope")
    require({p.stem for p in HERE.glob("*.lean")} == set(LOCAL), "Local module list")
    for name in LOCAL:
        add(name, (HERE / (name + ".lean")).read_bytes())
    require((len(modules), len(seen)) == (152, 987), "Positive history scope")
    print(f"PASS {len(INPUTS)} proof inputs, 128 donor modules / 854 reports, "
          "24 local modules / 133 theorem reports.", flush=True)
    return checker, modules, seen


def complete_mathlib(project, temp, env, modules, command):
    """Some cache releases omit a few imported Mathlib objects.
    Supplement from the pinned sources, only in the temporary directory."""
    package = project / ".lake/packages/mathlib"
    cache = package / ".lake/build/lib/lean"
    require(command(package, "git", "rev-parse", "HEAD").strip() == LIB, "Mathlib revision")
    missing = {}

    def visit(text):
        for module in IMPORT.findall(text):
            if not module.startswith("Mathlib.") or module in missing:
                continue
            path = Path(*module.split("."))
            if (cache / path.with_suffix(".olean")).is_file():
                continue
            source = path.with_suffix(".lean")
            code = subprocess.check_output(["git", "show", f"{LIB}:{source.as_posix()}"], cwd=package)
            require((package / source).read_bytes() == code, module)
            visit(code.decode())
            missing[module] = path

    for data, _ in modules.values():
        visit(data.decode())
    if not missing:
        return
    # Lean picks one root per namespace. Supply the cached Mathlib objects
    # by reference, without ever adding a prebuilt XuGap module to the path.
    for obj in (cache / "Mathlib").rglob("*.olean"):
        target = temp / obj.relative_to(cache)
        target.parent.mkdir(exist_ok=True, parents=True)
        target.symlink_to(obj)
    for name, path in missing.items():
        dest = temp / path.with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        out = command(project, "lean", "--trust=0", "-j1", "-R", str(package), "-o", str(dest),
                      str(package / path.with_suffix(".lean")), env=env)
        require(not out.strip(), out)
        print(f"Added missing Mathlib object {name} from pinned source", flush=True)


def check_reports(checker, name, output, expected):
    # Lean 4.19 prints this informational hint from 'abel' at line 64 of
    # the Git-checked ActualU2GWAlgebra.lean (blob f79ca736). The strict
    # parser still receives every axiom report and all other diagnostics.
    if name == "XuGap.ActualU2GWAlgebra":
        output = output.removeprefix("Try this: abel_nf\n")
    checker["reports"](output, expected)


def replay(project, checker, modules, names):
    paths = checker["dependencies"](project)
    cmd = checker["command"]
    with tempfile.TemporaryDirectory(prefix="positive-history-") as tmp:
        dest = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]), LEAN_NUM_THREADS="1")
        complete_mathlib(project, dest, env, modules, cmd)

        def run(name, data, expected):
            path = dest.joinpath(*name.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            output = cmd(project, "lean", "-j1", "--trust=0", "-DwarningAsError=true",
                         "-R", str(dest), "-o", str(path.with_suffix(".olean")), str(path), env=env)
            check_reports(checker, name, output, expected)

        for i, (module, (data, expected)) in enumerate(modules.items(), 1):
            run(module, data, expected)
            print(f"{i} {module} {len(expected)} checked", flush=True)
        joint = "".join(f"import {module}\n" for module in modules)
        joint += "".join(f"#print axioms {name}\n" for name in sorted(names))
        run("PositiveHistoryJoint", joint.encode(), names)
        print(f"PASS {len(modules)} fresh research modules, {len(names)} individual and "
              f"{len(names)} joint reports. Standard axioms only.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=DEFAULT)
    parser.add_argument("--sources-only", action="store_true")
    options = parser.parse_args()
    checked, files, declarations = sources()
    if not options.sources_only:
        replay(options.project.resolve(), checked, files, declarations)
