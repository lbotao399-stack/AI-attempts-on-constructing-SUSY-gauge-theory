#!/usr/bin/env python3
"""Check the Wilson retuning draft on the original formal tree. Read-only on the repository."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BASE = HERE.parent / "connected-cutoff"
sys.path.insert(0, str(REPO / "formal"))
import receipt

EXPECTED = """
    price_quarter_sum priceTail_step priceTail_top priceTail_nonneg
    price_quarter_scale price_ratio_error price_triangle price_convolution
    price_path_limit price_wilson_limit priceScalar_ofReal priceScalar_plus
    priceRail_exp pricePhase_complex pricePhase_entire pricePhase_conjugate
    priceInk_affine priceInk_complex priceInk_entire priceInk_conjugate
    price_mesh_ratio price_charged price_charged_force priceInk_sub
    priceInk_im price_matched_pair priceCorrPair_real price_step_charged
    priceForcePair_real priceStart_real priceStart_im_zero priceBranch_real
    price_depth_grows price_cap priceFilm_pair priceFilm
    price_bon price_branch_top price_partition_top price_retuned
    price_quarter_run price_quarter_native price_quarter_sharp_top price_course_solutions
    price_course_lower price_sharp_family price_family
""".split()


def main(work, rates_only=False):
    project = work / "project"
    pin = json.loads((REPO / "formal/upstream.json").read_text())
    differ = receipt.same_tree(work)
    if differ:
        raise SystemExit("Project source mismatch: " + str(differ[:5]))
    env = dict(os.environ, ELAN_HOME=str(work / "elan"), ELAN_TOOLCHAIN=pin["lean"],
               PATH=f"{work / 'elan/bin'}:{os.environ['PATH']}")
    sources = {}
    external = set()
    pending = set()

    def visit(module):
        if module in sources or module in external:
            return
        if module in pending:
            raise SystemExit(f"Import cycle at {module}")
        pending.add(module)
        rel = module.replace(".", "/") + ".lean"
        paths = [base / rel for base in (HERE, BASE) if (base / rel).is_file()]
        if not paths:
            external.add(module)
        else:
            if len(paths) != 1:
                raise SystemExit("Ambiguous local import: " + module)
            path = paths[0]
            for name in re.findall(r"^import ([\w.]+)", path.read_text(), re.M):
                visit(name)
            sources[module] = path
        pending.remove(module)

    root = "PriceRates" if rates_only else "PriceFamily"
    visit(root)
    if rates_only and set(sources) != {root}:
        raise SystemExit("The rate calculation must stand alone")
    expected_sources = {HERE / "PriceRates.lean"} if rates_only else set(HERE.glob("*.lean"))
    if {p for p in sources.values() if p.parent == HERE} != expected_sources:
        raise SystemExit("Some local modules were not imported")
    public = [name for p in HERE.glob("*.lean")
              for name in re.findall(r"^(?:theorem|lemma) (\w+)", p.read_text(), re.M)]
    if sorted(public) != sorted(EXPECTED):
        raise SystemExit("The public theorem inventory changed")
    if rates_only:
        if not external or not all(name.startswith("Mathlib.") for name in external):
            raise SystemExit("Unexpected import in the rate calculation")
        print("Checking only the analytic inequalities, not the lattice application.", flush=True)
    subprocess.run(["lake", "build", *sorted(external)], env=env, cwd=project, check=True)
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     env=env, cwd=project, text=True).strip()
    paths = [str((project / entry).resolve()) for entry in search.split(os.pathsep) if entry]
    cli = ["lean", "--trust=0", "-DautoImplicit=false"]
    with tempfile.TemporaryDirectory() as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp, *paths])
        for module, source in sources.items():
            rel = Path(module.replace(".", "/") + ".lean")
            dest = Path(tmp) / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(source.read_bytes())
            print("Checking", module, flush=True)
            subprocess.run([*cli, "-o", rel.with_suffix(".olean"), rel], env=env,
                           cwd=tmp, check=True)
        selected = EXPECTED
        if rates_only:
            selected = re.findall(r"^(?:theorem|lemma) (\w+)", sources[root].read_text(), re.M)
            if not selected or len(selected) != len(set(selected)):
                raise SystemExit("Empty or repeated rate declarations")
        names = {"Paper.Occupied." + name for name in selected}
        audit = f"import {root}\n" + "".join(
            f"#print axioms {name}\n" for name in sorted(names))
        (Path(tmp) / "Audit.lean").write_text(audit)
        result = subprocess.run([*cli, "Audit.lean"], env=env, cwd=tmp,
                                text=True, stdout=subprocess.PIPE)
        print(result.stdout)
        result.check_returncode()
        text = " ".join(result.stdout.split())
        seen = {n: set(re.split(r",\s*", a)) for n, a in re.findall(
            r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)}
        seen.update({n: set() for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
        if set(seen) != names or any(a - receipt.score.AXIOMS for a in seen.values()):
            raise SystemExit("Missing result or unexpected axiom")
        print(f"Verified {len(seen)} retuning theorems via {len(sources)} note modules.")


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[2:] not in ([], ["--rates-only"]):
        raise SystemExit("Usage: python3 -I -B replay.py WORK [--rates-only]")
    main(Path(sys.argv[1]).resolve(strict=True), len(sys.argv) == 3)
