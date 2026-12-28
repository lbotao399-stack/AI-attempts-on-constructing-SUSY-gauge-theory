#!/usr/bin/env python3
"""Frozen finite gate. It does not certify the missing physical inequality."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def main():
    manifest=json.loads((HERE/"verification_manifest.json").read_text())
    checked=[]
    for rel,expected in sorted(manifest["files"].items()):
        path=HERE/rel
        assert path.resolve().is_relative_to(HERE), rel
        assert path.is_file() and not path.is_symlink(), rel
        assert sha256(path.read_bytes())==expected, f"frozen file changed: {rel}"
        checked.append(rel)
    provenance=json.loads((HERE/"input_provenance.json").read_text())
    for record in provenance["copied_sources"]:
        data=(HERE/record["local"]).read_bytes()
        blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert blob==record["git_blob"], record["path"]
        assert sha256(data)==record["sha256"], record["path"]
    executions=[]
    for entry in manifest["checks"]:
        command=[sys.executable,"-I","-B",str(HERE/entry["script"])]
        result=subprocess.run(command,capture_output=True,text=True,check=False)
        if result.returncode:
            raise RuntimeError(f"{entry['script']} exited {result.returncode}\n{result.stderr}")
        actual=json.loads(result.stdout)
        expected=json.loads((HERE/entry["receipt"]).read_text())
        assert actual==expected, f"receipt mismatch: {entry['script']}"
        executions.append({"script":entry["script"],"receipt":entry["receipt"],
                           "exit_code":0,"frozen_receipt_equal":True,
                           "role":entry["role"]})
    print(json.dumps({
      "status":"PASS","science_files_sha256_checked":len(checked),
      "copied_source_records_git_blob_checked":len(provenance["copied_sources"]),
      "new_finite_checkers":5,"read_only_input_replays":2,
      "executions":executions,"actual_Wilson_g0_gt_b_certified":False,
      "actual_Wilson_integral_evaluated":False,
      "scope":"finite identities and frozen provenance; analytic theorems require written review"
    },indent=2,sort_keys=True))

if __name__=="__main__":
    main()
