#!/usr/bin/env python3
"""Rebuild the comparison modules in a temporary project. Never writes a score."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOTS = ["MarkedLimit", "PositiveType", "FlatHolonomy", "Paper.RetunedLimit"]
EXTRA = {
    "Charge": "RingTheory.Nilpotent.Exp",
    "Chiral": "Analysis.Normed.Algebra.MatrixExponential",
    "Free": "LinearAlgebra.Eigenspace.Triangularizable",
    "Grassmann": "Data.Matrix.ColumnRowPartitioned",
    "Pfaffian": "Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic",
    "Pushdown": "MeasureTheory.Function.FactorsThrough",
    "Target": "Topology.Algebra.Group.Matrix",
}
AUDIT = {
    "Paper.ConnectedCutoff": """remove_one telescope bound retuned finite vacuum_ne
       collar_closed collar_nhds restrict_weight restrict_mark compare plateau_exists
       no_flat_positive hard_finite compare_retuned column_tame compare_words
       centered_test_iff smooth_of_hard retuned_limit""",
    "Paper.Reflection": """sign_heat_bound heat_weight_bound marked_lipschitz
       heat_kernel_bound heat_marked_bound fine_kernel_bound fine_marked_bound
       fine_weight_bound fine_word_bound column_continuous fine_field_bound
       trace_locality local_trace_error absolute_entry_stability local_log_weight_error
       logarithmic_heat_bound logarithmic_heat_limit normalized_weight heat_ratio_comparison heat_ratio_limit
       all_orders_heat_bound all_orders_heat_limit polynomial_tilt_bound polynomial_tilt_limit
       trace_ratio_continuous trace_ratio_measurable marked_comparison marked_limit
       flat_holonomy_weight_lt""",
    "Paper.OrderedCumulants": """norm_sign connected_eq expand expansion_bound tendsto_iff
       scalar_sum retained_limit all_moments subword_univ subword_expand subword_bound
       lattice_expand lattice_expansion_bound lattice_limit""",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def source(module, project, normal):
    path = Path(module.replace(".", "/") + ".lean")
    local = HERE / path
    if local.is_file():
        return local.read_text()
    if not module.startswith("Paper."):
        return None
    text = (project / path).read_text()
    if normal:
        return text
    imports = "".join("import " + name + "\n" for name in
                      (HERE / "mathlib.txt").read_text().splitlines())
    text = text.replace("import Mathlib\n", imports)
    extra = EXTRA.get(module.removeprefix("Paper."))
    return f"import Mathlib.{extra}\n\n" + text if extra else text


def check(project, temp, normal):
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(temp), *paths]))
    cli = ["lean", "--trust=0", "-DautoImplicit=false"]
    visited = set()

    def build(module):
        if module in visited:
            return
        src = source(module, project, normal)
        if src is None:
            return
        for parent in re.findall(r"^import ([\w.]+)", src, re.M):
            build(parent)
        path = Path(module.replace(".", "/") + ".lean")
        (temp / path).parent.mkdir(exist_ok=True, parents=True)
        (temp / path).write_text(src)
        print("Checking", module, flush=True)
        subprocess.run([*cli, "-o", path.with_suffix(".olean"), path],
                       cwd=temp, env=env, check=True)
        visited.add(module)

    for root in ROOTS:
        build(root)
    names = [ns + "." + n for ns, members in AUDIT.items() for n in members.split()]
    lines = [f"import {m}" for m in ROOTS] + [f"#print axioms {n}" for n in names]
    (temp / "Audit.lean").write_text("\n".join(lines) + "\n")
    out = subprocess.run([*cli, "Audit.lean"], cwd=temp, env=env,
                         text=True, stdout=subprocess.PIPE)
    print(out.stdout)
    out.check_returncode()
    text = " ".join(out.stdout.split())
    got = {n: set(re.split(r",\s*", a)) for n, a in
           re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)}
    got.update({n: set() for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
    if set(got) != set(names) or any(ax - AXIOMS for ax in got.values()):
        raise SystemExit("Incomplete coverage or unexpected axiom")
    print(f"Checked {len(names)} comparison results in {len(visited)} modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="assembled Lean project under formal/setup.sh")
    parser.add_argument("--normal-imports", action="store_true",
                        help="keep the umbrella Mathlib imports of all parent modules")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.project.resolve(strict=True), Path(tmp), args.normal_imports)
