#!/usr/bin/env python3
"""Verify this W2 packet and replay its finite controls.

No analytic theorem or scientific milestone is certified by this program.
The four original exact controls use only the Python standard library.
The massless scope addendum also uses pinned SymPy for exact polynomial
algebra. The optional unchanged PR124 numerical verifier requires NumPy
and retains its original assertions.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
EXACT = (
    ("uniform_block/verify_gap_calendar.py",
     "uniform_block/gap_calendar_certificate.json"),
    ("body_soul/verify_reality_sources.py",
     "body_soul/reality_sources_certificate.json"),
    ("verify_composition.py", "composition_certificate.json"),
    ("determinant_rep/verify_connected_far.py", "determinant_rep/certificate.json"),
    ("uniform_block/verify_massless_calendar.py",
     "uniform_block/massless_calendar_certificate.json"),
)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def hashes():
    manifest = json.loads((HERE / "verification_manifest.json").read_text())
    for item in manifest["files"]:
        path = HERE / item["path"]
        assert path.is_file(), str(path)
        assert path.stat().st_size == item["bytes"], item["path"]
        assert sha256(path) == item["sha256"], item["path"]
        assert git_blob(path) == item["git_blob"], item["path"]
    return len(manifest["files"])


def replay_exact():
    records = []
    with tempfile.TemporaryDirectory(prefix="october-w2-exact-") as directory:
        temporary = Path(directory)
        for index, (script, certificate) in enumerate(EXACT):
            output = temporary / (str(index) + ".json")
            command = [sys.executable, "-I", "-B", str(HERE / script),
                       "--output", str(output)]
            process = subprocess.run(command, text=True, capture_output=True)
            if process.returncode:
                raise RuntimeError(script + " failed:\n" + process.stdout + process.stderr)
            assert output.read_bytes() == (HERE / certificate).read_bytes(), script
            assert json.loads(output.read_text())["status"] == "PASS", script
            records.append({
                "script": script, "script_sha256": sha256(HERE / script),
                "certificate": certificate, "certificate_sha256": sha256(output),
                "command": "python -I -B " + script + " --output <temporary.json>",
                "exit_code": process.returncode,
                "stdout": process.stdout, "stderr": process.stderr,
                "byte_identical_certificate": True,
            })
            print(script + ": PASS; certificate byte-identical", flush=True)
    return records


def replay_note15():
    source = HERE / "uniform_block" / "inputs" / "verify15.py"
    assert git_blob(source) == "5f50e9fbfa458b56abd2bf696fdf4ca9313902a5"
    with tempfile.TemporaryDirectory(prefix="october-w2-note15-") as directory:
        local = Path(directory) / "verify15.py"
        shutil.copyfile(source, local)
        environment = os.environ.copy()
        environment.update(OPENBLAS_NUM_THREADS="2", OMP_NUM_THREADS="2")
        command = [sys.executable, "-I", "-B", str(local)]
        process = subprocess.run(command, env=environment, text=True,
                                 capture_output=True)
        if process.returncode:
            raise RuntimeError("Original note15 verifier failed:\n" +
                               process.stdout + process.stderr)
        output = local.with_name("majorana_block_verification.json")
        data = json.loads(output.read_text())
        assert data["seed"] == 20261125
        return {"script_sha256": sha256(source), "exit_code": process.returncode,
                "stdout": process.stdout, "stderr": process.stderr,
                "result": data,
                "scope": "Original floating-point assertions at their original tolerances; not an exact or all-scale proof."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--with-note15", action="store_true")
    parser.add_argument("--output", type=Path,
                        help="Optional new execution receipt outside the packet.")
    args = parser.parse_args()
    if args.check_only and args.with_note15:
        parser.error("--check-only cannot be combined with --with-note15.")
    if args.output and (args.output.resolve() == HERE or
                        HERE in args.output.resolve().parents):
        parser.error("Keep a new execution receipt outside the immutable packet.")
    count = hashes()
    result = {"status": "PASS", "human_operator": "Li Botao",
              "author": "ChatGPT, GPT-6 Astra Pro, coordinating root",
              "python": platform.python_version(), "platform": platform.platform(),
              "manifest_files_checked": count, "exact_replays": [],
              "scope": "Artifact integrity and finite controls only; no analytic theorem, full W2 or milestone completion."}
    if not args.check_only:
        result["exact_replays"] = replay_exact()
    if args.with_note15:
        result["note15_replay"] = replay_note15()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "files_checked": count,
                      "exact_replays": len(result["exact_replays"]),
                      "note15_replayed": args.with_note15}, sort_keys=True))


if __name__ == "__main__":
    main()
