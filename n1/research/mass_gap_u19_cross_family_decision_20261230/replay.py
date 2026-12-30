"""Replay the U19 interface and non-vacuity checks. No gap proof is imported."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
PIN = "d166fd5f374cb55a3659b9b37fc45402be808fea"
BASE = "n1/research/"
LIB = {"XuGap": "mass_gap_u01_finite_input_20261228",
       "GoT": "gap_of_theory_20261227",
       "LatticeGap": "lattice_gap_statement_20261229"}
SUPPORT = ["VacuumValue", "JointSpectrum", "BorelCalculus", "VectorMeasure",
           "SymbolBound", "CalculusLaws"]
REPORTS = """Final Existence Final.vacuum final_of_existence FinalMassless.final
FinalAE.final expect_rows expect_one Trajectory.sites_unbounded null_strict
mean_corr_unique excited_of_good not_limit_zero not_ren_zero sym_of_clauses""".split()


def source(name):
    prefix = name.split(".")[0]
    rel = name.replace(".", "/") + ".lean"
    file = rel.split("/")[-1] if prefix == "XuGap" else rel
    path = BASE + LIB[prefix] + "/" + file
    data = subprocess.check_output(["git", "show", PIN + ":" + path], cwd=ROOT).decode()
    if name == "LatticeGap.Final":
        # Retain the declarations verbatim except the single application of
        # the historical 2107-module implication. Bind its type explicitly.
        old = "theorem final_of_existence (h : Existence)"
        if data.count(old) != 1 or data.count("import GapOfTheory\n") != 1:
            raise ValueError("unexpected Final layout")
        data = data.replace("import GapOfTheory\n",
                            "".join(f"import GoT.Proof.{m}\n" for m in SUPPORT))
        data = data.replace(old, "theorem final_of_existence (gapOfTheory : GapOfTheory) (h : Existence)")
    return rel, data


def replay(stage, deps):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join([str(stage), deps]), LEAN_NUM_THREADS="1")
    lean = ["lean", "-j1", "--trust=0"]
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    if "version 4.19.0," not in version:
        raise RuntimeError(version)
    print(version.strip())
    done = set()

    def build(name):
        if name in done or name.split(".")[0] in {"Mathlib", "Lean", "Init", "Std", "Batteries"}:
            return
        rel, data = source(name)
        for dep in re.findall(r"^import (\S+)", data, re.M):
            build(dep)
        src = stage / rel
        src.parent.mkdir(exist_ok=True, parents=True)
        src.write_text(data)
        print("build", name, flush=True)
        subprocess.run([*lean, "-o", rel[:-5] + ".olean", rel], cwd=stage, env=env, check=True)
        done.add(name)

    build("LatticeGap.Checks")
    build("LatticeGap.Nodes")
    (stage / "Projection.lean").write_bytes(Path(__file__).with_name("Projection.lean").read_bytes())
    subprocess.run([*lean, "-DwarningAsError=true", "-o", "Projection.olean", "Projection.lean"],
                   cwd=stage, env=env, check=True)
    client = "import Projection\nimport LatticeGap.Checks\nimport LatticeGap.Nodes\n"
    client += "open LatticeGap GoT\nexample : Prop := Final\nexample : Prop := Existence\n"
    client += "example : GapOfTheory → Existence → Final := final_of_existence\n"
    names = ["LatticeGap." + name for name in REPORTS]
    names += ["U19Review." + name for name in ("spectral_support", "projector", "exact_sector", "selected")]
    client += "".join(f"#print axioms {name}\n" for name in names)
    (stage / "Review.lean").write_text(client)
    run = subprocess.run([*lean, "Review.lean"], cwd=stage, env=env,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(run.stdout, end="")
    run.check_returncode()
    for name in names:
        m = re.findall(r"^'" + re.escape(name) +
                       r"' depends on axioms: \[([^\]]*)\]$", run.stdout, re.M)
        if len(m) != 1 or not set(m[0].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(name)
    print(f"PASS {len(done)} upstream modules and Projection, {len(names)} reports. GapOfTheory is a premise.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependencies", required=True, help="absolute Lean library search path for Mathlib 4.19")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), args.dependencies)
