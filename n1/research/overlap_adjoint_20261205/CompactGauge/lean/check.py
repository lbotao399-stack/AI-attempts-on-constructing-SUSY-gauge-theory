"""Check any one independent proof, or all, against a pinned Mathlib checkout."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PINS = {
    "4.19.0": "c44e0c8ee63ca166450922a373c7409c5d26b00b",
    "4.32.0": "81a5d257c8e410db227a6665ed08f64fea08e997",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOTS = {
    "Corner": ("walk_rotation", "open_end"),
    "Incidence": ("vacant_third", "incident_inverse", "mask_centering"),
    "Detection": ("reflected_coefficient", "incident_absorption", "trace_elimination", "split_detected"),
    "Averages": ("stress_sum",),
    "Adjoint": ("heat_adjoint",),
    "Selection": ("common_subsequence",),
    "Coercivity": ("centered_gap", "inverse_of_form", "lifted_inverses"),
}


def run(args, **kw):
    return subprocess.run(args, text=True, check=True, **kw)


def check(module, lean, paths):
    src = ROOT / (module + ".lean")
    names = ["CompactGauge." + k for k in ROOTS[module]]
    if any(not line.startswith("import Mathlib.") for line in
           src.read_text().splitlines() if line.startswith("import ")):
        raise SystemExit("expected Mathlib imports only")
    with tempfile.TemporaryDirectory() as d:
        flags = [lean, "--trust=0", "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([d, *paths]), LEAN_NUM_THREADS="1")
        run([*flags, "-o", str(Path(d) / (module + ".olean")), src.name], cwd=ROOT, env=env)
        audit = Path(d) / "Audit.lean"
        audit.write_text(f"import {module}\n" + "".join("#print axioms " + s + "\n" for s in names))
        out = run([*flags, audit.name], cwd=d, env=env, stdout=subprocess.PIPE).stdout
        plain = " ".join(out.split())
        for name in names:
            match = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", plain)
            if match:
                axioms = set(match[1].replace(" ", "").split(",")) - {""}
            elif f"'{name}' does not depend on any axioms" in plain:
                axioms = set()
            else:
                raise SystemExit("missing declaration " + name + "\n" + out)
            if axioms - ALLOWED:
                raise SystemExit(name + " has additional axioms " + repr(axioms - ALLOWED))
            print(module, name, sorted(axioms), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("modules", nargs="*", help="module basenames, default all")
    args = p.parse_args()
    lean = os.environ.get("LEAN", "lean")
    version = run([lean, "--version"], stdout=subprocess.PIPE).stdout
    key = re.search(r"version ([0-9.]+),", version)[1]
    if key not in PINS:
        raise SystemExit("unrecognized Lean version " + version)
    paths = [str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep)
             if x and Path(x).is_dir() and "packages" in Path(x).parts]
    matches = [Path(x) for x in paths if (Path(x) / "Mathlib").is_dir()]
    if len(matches) != 1:
        raise SystemExit("expected one Mathlib build in Lake packages")
    repo = matches[0].parents[3]
    pin = run(["git", "-C", str(repo), "rev-parse", "HEAD"], stdout=subprocess.PIPE).stdout.strip()
    if pin != PINS[key]:
        raise SystemExit(f"wrong Mathlib revision {pin}")
    print("Lean", key, "Mathlib", pin, flush=True)
    if {s.stem for s in ROOT.glob("*.lean")} != set(ROOTS):
        raise SystemExit("unregistered or missing file")
    for module in args.modules or ROOTS:
        check(module, lean, paths)


if __name__ == "__main__":
    main()
