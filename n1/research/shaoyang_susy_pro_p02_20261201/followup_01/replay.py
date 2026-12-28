#!/usr/bin/env python3
"""Read-only FU01 replay; exact algebra and provenance, not endpoint acceptance."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
ROOT = PARENT.parents[2]
RUNS = [
    ("verify_boundary_channels.py", "results/boundary_channels.json"),
    ("verify_tilt_intertwiner.py", "results/tilt_intertwiner.json"),
    ("verify_signed_projected_channel.py", "results/signed_projected_channel.json"),
    ("verify_finite_signed_interval.py", "results/finite_signed_interval.json"),
    ("reviews/verify_fu01_review.py", "results/independent_result.json"),
]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def member(base, name):
    p = (base/name).resolve()
    assert base in p.parents and p.is_file(), name
    return p

def main():
    manifest = json.loads((HERE/"manifest.json").read_text())
    actual = {str(p.relative_to(HERE)) for p in HERE.rglob("*")
              if p.is_file() and p.name != "manifest.json"}
    assert actual == {x["path"] for x in manifest["files"]}
    for row in manifest["files"]:
        assert sha(member(HERE,row["path"]).read_bytes()) == row["sha256"], row["path"]
    sources = json.loads((HERE/"sources.json").read_text())
    for row in sources["sources"]:
        data = member(HERE,row["path"]).read_bytes()
        assert sha(data) == row["sha256"] and blob(data) == row["git_blob"], row["path"]
    for row in sources["unchanged_base_packet"]:
        assert sha(member(PARENT,row["path"]).read_bytes()) == row["sha256"], row["path"]
    for row in sources["unchanged_shared_files"]:
        assert sha(member(ROOT,row["path"]).read_bytes()) == row["sha256"], row["path"]
    review = json.loads((HERE/"reviews/review_bindings.json").read_text())
    for row in review["reviewed_files"]:
        assert sha(member(HERE,row["path"]).read_bytes()) == row["sha256"], row["path"]
    prior = subprocess.run([sys.executable,"-I","-B",str(PARENT/"replay.py")],
                           cwd=ROOT,capture_output=True,text=True,check=True)
    assert not prior.stderr
    prior_receipt = json.loads(prior.stdout)
    assert prior_receipt["status"] == "pass" and prior_receipt["programs_replayed"] == 8
    for program,result in RUNS:
        run = subprocess.run([sys.executable,"-I","-B",str(HERE/program)],
                             cwd=ROOT,capture_output=True,text=True,check=True)
        assert not run.stderr
        assert run.stdout == (HERE/result).read_text(), program
    for row in manifest["files"]:
        assert sha(member(HERE,row["path"]).read_bytes()) == row["sha256"], row["path"]
    interval = json.loads((HERE/"results/finite_signed_interval.json").read_text())
    assert interval["verdict"] == "NO_SIGN_FROM_THIS_INTERVAL"
    print(json.dumps({
        "status":"pass",
        "new_exact_programs":len(RUNS),
        "new_saved_results_matched":len(RUNS),
        "prior_exact_programs":prior_receipt["programs_replayed"],
        "prior_packet_files_unchanged":len(sources["unchanged_base_packet"]),
        "prior_protected_files_unchanged":prior_receipt["protected_files_unchanged"],
        "new_exact_source_copies":len(sources["sources"]),
        "prior_exact_source_copies":prior_receipt["source_copies"],
        "shared_files_unchanged":len(sources["unchanged_shared_files"]),
        "review_bound_files":len(review["reviewed_files"]),
        "own_manifest_files":len(manifest["files"]),
        "old_sewing_error_improved":False,
        "finite_outer_interval_N_min":600006,
        "finite_outer_intervals_contain_zero":True,
        "physical_polarization_verified":False,
        "physical_frequency_onset":None,
        "original_gauge_integrals_evaluated":0,
        "endpoint_signs_certified":0,
        "repository_writes_by_replay":0,
        "scope":"exact finite checks and stated analytic proofs; conditional margins are not physical endpoint acceptance"
    },indent=2,sort_keys=True))

if __name__ == "__main__":
    main()
