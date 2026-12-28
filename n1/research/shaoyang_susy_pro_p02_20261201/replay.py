#!/usr/bin/env python3
"""Read-only exact replay of the P02 packet. Python standard library only."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUNS = [
    ("verify_conditional_dependence.py", "results/conditional_dependence.json"),
    ("verify_source_sewing.py", "results/source_sewing.json"),
    ("verify_orbit_covariance.py", "results/orbit_covariance.json"),
    ("verify_complete_source_constants.py", "results/complete_source_constants.json"),
    ("verify_open_source.py", "results/open_source.json"),
    ("reviews/review_rank.py", "results/review_rank.txt"),
    ("reviews/review_dyson.py", "results/review_dyson.txt"),
    ("reviews/review_frequency.py", "results/review_frequency.txt"),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def local_file(rel):
    path = (HERE / rel).resolve()
    assert HERE in path.parents, ("path outside packet", rel)
    assert path.is_file(), ("missing packet file", rel)
    return path


def main():
    manifest = json.loads((HERE / "packet_manifest.json").read_text())
    for item in manifest["files"]:
        assert sha(local_file(item["path"]).read_bytes()) == item["sha256"], item["path"]

    sources = json.loads((HERE / "sources.json").read_text())
    for item in sources["sources"]:
        data = local_file(item["vendored_path"]).read_bytes()
        assert sha(data) == item["sha256"], item["vendored_path"]
        assert git_blob(data) == item["git_blob"], item["vendored_path"]
    for item in sources["protected_inputs"]:
        data = (ROOT / item["path"]).read_bytes()
        assert sha(data) == item["sha256"], ("protected file changed", item["path"])
        assert git_blob(data) == item["git_blob"], item["path"]

    reviews = []
    for name in ["reviews/review_bindings.json", "reviews/frequency_review_bindings.json"]:
        data = json.loads(local_file(name).read_text())
        for item in data["reviewed_files"]:
            assert sha(local_file(item["path"]).read_bytes()) == item["sha256"], item["path"]
        reviews.append({"binding_file": name, "files": len(data["reviewed_files"])})

    for program, result in RUNS:
        proc = subprocess.run([sys.executable, "-I", "-B", str(local_file(program))],
                              cwd=ROOT, capture_output=True, text=True, check=True)
        assert not proc.stderr, (program, proc.stderr)
        assert proc.stdout == local_file(result).read_text(), ("saved output differs", program)

    print(json.dumps({
        "status": "pass",
        "source_copies": len(sources["sources"]),
        "protected_files_unchanged": len(sources["protected_inputs"]),
        "frozen_packet_files": len(manifest["files"]),
        "programs_replayed": len(RUNS),
        "saved_results_matched": len(RUNS),
        "review_bindings": reviews,
        "repository_writes_by_replay": 0,
        "original_gauge_integrals_evaluated": 0,
        "endpoint_signs_certified": 0,
        "scope": "finite exact algebra and provenance; analytic proofs retain their stated dependencies"
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
