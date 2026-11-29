#!/usr/bin/env python3
"""Verify frozen packet bytes and optionally replay its declared exact checks.

The replay evaluates auxiliary algebra and provenance, not a Wilson integral.
It is read-only and resolves every path relative to this packet.
"""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
INPUT_COMMIT = "c8b274878f901690f7f3a9e6861bcdaba3c1fdf3"
INPUT_TREE = "352b70b2cac5afa684992af3afd65d48dc84ab47"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_file(name):
    relative = PurePosixPath(name)
    require(not relative.is_absolute() and ".." not in relative.parts,
            "A packet path must stay inside the packet: " + name)
    path = ROOT.joinpath(*relative.parts)
    require(path.resolve().is_relative_to(ROOT), "A packet path escaped its root: " + name)
    require(path.is_file(), "Missing packet file: " + name)
    return path


def verify_files(manifest):
    declared = {record["path"] for record in manifest["files"]}
    require(len(declared) == len(manifest["files"]), "Duplicate manifest paths")
    actual = {path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*")
              if path.is_file() and path.name != "verification_manifest.json"}
    require(actual == declared,
            "Packet inventory differs: " + repr(sorted(actual.symmetric_difference(declared))))
    for record in manifest["files"]:
        data = local_file(record["path"]).read_bytes()
        require(len(data) == record["bytes"], "Changed file length: " + record["path"])
        require(hashlib.sha256(data).hexdigest() == record["sha256"],
                "Changed SHA256: " + record["path"])
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
        require(git_blob == record["git_blob"], "Changed Git blob: " + record["path"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="Replay only the exact scripts declared in the frozen manifest")
    options = parser.parse_args()
    manifest = json.loads(local_file("verification_manifest.json").read_text())
    require(manifest["input_commit"] == INPUT_COMMIT, "Wrong scientific input commit")
    require(manifest["input_tree"] == INPUT_TREE, "Wrong scientific input tree")
    require(manifest["completion_credit_claimed"] == "0", "No completion increment is proved")
    require(manifest["reviewed_score"] == "1011/25", "The reviewed score must remain unchanged")
    verify_files(manifest)

    provenance = json.loads(local_file("input_provenance.json").read_text())
    require(provenance["input_commit"] == INPUT_COMMIT and provenance["input_tree"] == INPUT_TREE,
            "Provenance and scientific input differ")
    require(provenance["claimed_new_completion_credit"] == "0", "Provenance claims unproved credit")

    scientific_groups = 0
    replays = []
    for replay in manifest["replays"]:
        expected = json.loads(local_file(replay["receipt"]).read_text())
        if replay["kind"] == "auxiliary_scientific_method":
            scientific_groups += expected[replay["groups_key"]]
        else:
            require(replay["kind"] == "provenance", "Unknown replay scope")
        if options.replay:
            completed = subprocess.run(
                [sys.executable, "-I", "-B", str(local_file(replay["script"]))],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=180,
            )
            observed = json.loads(completed.stdout)
            require(observed == expected, "Replay differs from frozen receipt: " + replay["script"])
            replays.append({"script": replay["script"], "kind": replay["kind"], "status": "passed"})
    require(scientific_groups == manifest["auxiliary_scientific_method_groups"],
            "Declared method group total differs from the executed receipts")
    # Recheck after all scripts: the declared default replay is read-only.
    verify_files(manifest)
    print(json.dumps({
        "status": "passed",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "frozen_packet_files_excluding_manifest": len(manifest["files"]),
        "replayed": options.replay,
        "replays": replays,
        "auxiliary_scientific_method_groups": scientific_groups,
        "source_byte_checks_are_scientific_groups": False,
        "original_SU2_Wilson_integrals_evaluated": 0,
        "physical_endpoint_or_tuned_family_proved": False,
        "completion_credit_claimed": "0",
        "reviewed_score": "1011/25",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

