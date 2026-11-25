"""Check the reconstructed endpoints against an already built October submission."""

import argparse
from contextlib import contextmanager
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
    "OctoberSelection": ("select_wilson_run", "source_run_selection", "source_run_selection_eq",
                         "native_bill_on_history"),
    "OctoberRefinement": ("funded_refinements",),
    "OctoberAcceptance": ("finite_law_and_mass", "accepted_from_source_witness"),
    "OctoberConstruction": ("analytic_at_order", "analytic_existence", "detailed_construction"),
    "OctoberEndpoints": ("from_construction_run", "combined", "joint", "ope"),
    "SU2Dimension": ("su2_lie_dimension", "su2_trace_color_factor", "su2_trace_limit_of_color",
                     "su2_casimir", "su2_slope_constant"),
    "OctoberSU2": ("su2_funded_observables", "su2_theory"),
    "OctoberEndpointAudit": (),
}
PAIRS = {
    "joint": "YangMills.jointExistence",
    "combined": "YMReview.Acceptance.combined_acceptance",
    "ope": "YMReview.OPE.constructed",
    "analytic_existence": "YM.Nonperturbative.existence",
    "detailed_construction": "YangMills.constructed",
    "su2_theory": "YangMills.su2Theory",
}
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
HERE = Path(__file__).resolve().parent


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@contextmanager
def replay_lock(out):
    # The kernel releases the lock on exit, including an interrupted replay.
    with (out / ".replay.lock").open("a+b") as lock:
        try:
            if os.name == "nt":
                import msvcrt
                if lock.tell() == 0:
                    lock.write(b"0")
                    lock.flush()
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as error:
            raise RuntimeError(f"Another replay owns {out}") from error
        yield


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, help="Built October source containing lakefile.toml")
    parser.add_argument("review_objects", type=Path, help="Compiled committee review-objects directory")
    parser.add_argument("output", type=Path, help="New directory for local objects, logs and receipt")
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    parser.add_argument("--resume", action="store_true",
                        help="Continue an interrupted replay after verifying its completed prefix")
    args = parser.parse_args()
    source = args.submission.resolve()
    review = args.review_objects.resolve()
    out = args.output.resolve()
    if args.resume:
        if not (out / "result.json").is_file():
            parser.error("--resume needs the previous result.json in the output directory")
    else:
        out.mkdir(parents=True, exist_ok=False)
    with replay_lock(out):
        replay(args, source, review, out)


def replay(args, source, review, out):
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
    for name in ("CombinedAcceptance", "AcceptanceSpec", "OPECheck", "OPESpec"):
        record["review_modules"][name] = sha256(review / (name + ".olean"))
    receipt = out / "result.json"
    previous = {}
    if args.resume:
        saved = json.loads(receipt.read_text())
        if saved["lean"] != version or saved["review_modules"] != record["review_modules"]:
            raise RuntimeError("Lean or committee objects differ from the interrupted replay")
        previous = saved["exercises"]
    manifest = sha256(source / "SOURCES.sha256")
    if manifest != "7b4aefb2b7554495342c87ae9123e3e4137d02f0c03a08ed3eefe5988f4d9329":
        raise RuntimeError("Unexpected October source manifest")
    record["source_manifest_sha256"] = manifest

    def checkpoint():
        temporary = receipt.with_suffix(".json.tmp")
        temporary.write_text(json.dumps(record, indent=2) + "\n")
        temporary.replace(receipt)

    try:
        for name, declarations in DECLARATIONS.items():
            src = HERE / (name + ".lean")
            obj = out / (name + ".olean")
            log = out / (name + ".log")
            source_hash = sha256(src)
            cached = previous.get(name, {})
            if (cached.get("exit") == 0 and obj.is_file() and log.is_file()
                    and cached.get("source_sha256") == source_hash
                    and cached.get("object_sha256") == sha256(obj)
                    and cached.get("log_sha256") == sha256(log)):
                record["exercises"][name] = cached
                print(f"{name} already verified", flush=True)
                continue
            # Re-elaborate each later module against the new dependency prefix.
            previous = {}
            checkpoint()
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
            if sha256(src) != source_hash:
                raise RuntimeError(f"Source changed during elaboration: {src}")
            row = {"source_sha256": source_hash, "exit": result.returncode,
                   "log_sha256": sha256(log), "axioms": reports}
            record["exercises"][name] = row
            if result.returncode or re.search(r": warning:", content):
                raise RuntimeError(f"{name} failed its Lean or warning check: {log}")
            namespace = "YM.OctoberReview" if name == "SU2Dimension" else "OctoberRecovery"
            if set(reports) != {f"{namespace}.{d}" for d in declarations}:
                raise RuntimeError(f"Unexpected axiom report in {log}")
            if any(set(axioms) - AXIOMS for axioms in reports.values()):
                raise RuntimeError(f"Unapproved axiom in {log}")
            if name == "OctoberEndpointAudit":
                matches = re.findall(r"^OctoberRecovery\.(\w+) matches ([\w.]+); .+$", content, re.M)
                if len(matches) != len(PAIRS) or dict(matches) != PAIRS:
                    raise RuntimeError(f"Incomplete endpoint type and dependency checks in {log}")
                if "Positive control found the original joint" not in content:
                    raise RuntimeError(f"Missing positive control in {log}")
                row["dependency_checks"] = content.splitlines()
            row["object_sha256"] = sha256(obj)
            checkpoint()
            print(f"{name} passed", flush=True)
        record["status"] = "passed"
    except BaseException as error:
        record.update(status="failed", error=str(error))
        raise
    finally:
        checkpoint()


if __name__ == "__main__":
    main()
