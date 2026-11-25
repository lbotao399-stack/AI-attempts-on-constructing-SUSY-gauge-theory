"""Check the reconstructed endpoints against an already built October submission."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


DECLARATIONS = {
    "OctoberRunningSecants": ("finite_secant", "extracted_secants"),
    "OctoberFinal": ("public_of_final", "public_of_analytic_existence"),
    "OctoberEndpoints": ("from_construction_run", "combined", "joint", "ope"),
    "OctoberEndpointAudit": (),
}
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
HERE = Path(__file__).resolve().parent


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, help="Built October source containing lakefile.toml")
    parser.add_argument("review_objects", type=Path, help="Compiled committee review-objects directory")
    parser.add_argument("output", type=Path, help="New directory for local objects, logs and receipt")
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    args = parser.parse_args()
    source = args.submission.resolve()
    review = args.review_objects.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"

    def lake(*command):
        return subprocess.check_output([args.lake, "env", *command], cwd=source, env=env, text=True).strip()

    lean = lake("which", "lean")
    version = lake("lean", "--version")
    if "version 4.32.0," not in version or "8c9756b28d64dab099da31a4c09229a9e6a2ef35" not in version:
        raise RuntimeError(f"Unexpected October toolchain: {version}")
    base = lake("printenv", "LEAN_PATH")
    env["LEAN_PATH"] = os.pathsep.join([str(out), str(review), base])
    record = {"lean": version, "status": "running", "review_modules": {}, "exercises": {}}
    for name in ("CombinedAcceptance", "OPECheck", "OPESpec"):
        record["review_modules"][name] = sha256(review / (name + ".olean"))
    receipt = out / "result.json"
    try:
        for name, declarations in DECLARATIONS.items():
            src = HERE / (name + ".lean")
            obj = out / (name + ".olean")
            log = out / (name + ".log")
            with log.open("w") as stream:
                result = subprocess.run(
                    [lean, "-j1", "--root=" + str(HERE), "-o", str(obj), str(src)],
                    cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT,
                )
            content = log.read_text()
            reports = {
                symbol: [a.strip() for a in axioms.split(",") if a.strip()]
                for symbol, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", content)
            }
            row = {"source_sha256": sha256(src), "exit": result.returncode,
                   "log_sha256": sha256(log), "axioms": reports}
            record["exercises"][name] = row
            if result.returncode or re.search(r": warning:", content):
                raise RuntimeError(f"{name} failed its Lean or warning check: {log}")
            if set(reports) != {"OctoberRecovery." + d for d in declarations}:
                raise RuntimeError(f"Unexpected axiom report in {log}")
            if any(set(axioms) - AXIOMS for axioms in reports.values()):
                raise RuntimeError(f"Unapproved axiom in {log}")
            row["object_sha256"] = sha256(obj)
            print(f"{name} passed", flush=True)
        record["status"] = "passed"
    except BaseException as error:
        record.update(status="failed", error=str(error))
        raise
    finally:
        receipt.write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
