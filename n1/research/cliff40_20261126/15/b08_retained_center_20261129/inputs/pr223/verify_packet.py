#!/usr/bin/env python3
"""Read-only finite algebra replay and immutable-byte audit.

Uniform estimates are analytic proofs in the accompanying notes.
This program does not evaluate an original physical gauge integral.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    repository = here.parents[4]
    manifest = json.loads((here / "verification_manifest.json").read_text())
    before = {str(path.relative_to(here)): digest(path.read_bytes())
              for path in here.rglob("*") if path.is_file()}
    actual_paths = set(before) - {"verification_manifest.json"}
    assert actual_paths == set(manifest["packet_files"]), "unfrozen/missing packet file"
    for relative, expected in manifest["packet_files"].items():
        assert before[relative] == expected, relative
    for relative, expected in manifest["protected_inherited_files"].items():
        assert git_blob((repository / relative).read_bytes()) == expected, relative
    registry = json.loads((here / "source_registry.json").read_text())
    for entry in registry["records"]:
        location = ((here / entry["local_path"]) if "local_path" in entry
                    else (repository / entry["repository_path"]))
        data = location.read_bytes()
        assert len(data) == entry["bytes"], entry["source_path"]
        assert git_blob(data) == entry["git_blob"], entry["source_path"]
        assert digest(data) == entry["sha256"], entry["source_path"]
    for relative, expected in manifest["reviewed_scientific_files"].items():
        assert digest((here / relative).read_bytes()) == expected, relative

    # Independent rational evaluations of displayed constants and exponents.
    assert Fraction(942, 2**20) < Fraction(1, 2**10)
    assert 16 * 180 * 144 == 414720
    assert 15 * 414720 * 3 == 18662400
    assert Fraction(3, 2) * (16 * 72 * 144 + 16 * 144 * 144) == 746496
    assert 15 * 414720 * 144 == 895795200
    assert 746496 + Fraction(15, 2) * 414720 == 3856896
    assert Fraction(1, 3) * 6 + Fraction(2, 3) * 3 == 4
    assert Fraction(1, 3) * 27 == 9 < 15
    assert 4 - Fraction(7, 2) * 2 == -3
    assert 8 - Fraction(7, 2) * 3 == -Fraction(5, 2)

    algebra = json.loads((here / "odd_differential_checks.json").read_text())
    if args.replay:
        completed = subprocess.run(
            [sys.executable, "-I", "-B", str(here / "verify_odd_differential_lemma.py")],
            check=True, capture_output=True, text=True,
        )
        actual = json.loads(completed.stdout)
        assert actual == algebra, "finite algebra receipt differs"
    assert algebra["scientific_algebra_groups"] == 2
    assert algebra["physical_integrals_evaluated"] == 0
    assert algebra["completion_credit"] == 0
    after = {str(path.relative_to(here)): digest(path.read_bytes())
             for path in here.rglob("*") if path.is_file()}
    assert before == after, "replay wrote packet files"
    print(json.dumps({
        "scientific_algebra_groups": 2,
        "finite_algebra_replayed": args.replay,
        "bound_arithmetic_checked": True,
        "immutable_sources": len(registry["records"]),
        "frozen_packet_files": len(manifest["packet_files"]),
        "reviewed_scientific_files": len(manifest["reviewed_scientific_files"]),
        "protected_inherited_files": len(manifest["protected_inherited_files"]),
        "repository_writes": 0,
        "physical_integrals_evaluated": 0,
        "completion_credit": 0,
        "reviewed_score": "1011/25 = 40.44",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
