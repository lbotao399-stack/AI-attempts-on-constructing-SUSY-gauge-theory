#!/usr/bin/env python3
"""Read-only frozen packet/source/replay gate; no scoring authority."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PACKET=Path(__file__).resolve().parent
ROOT=PACKET.parents[4]


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def checkout(path,require):
    p=subprocess.run(["git","-C",str(path),"rev-parse","HEAD"],
                     capture_output=True,text=True)
    if p.returncode:
        if require:
            raise RuntimeError("Required exact checkout unavailable: "+str(path))
        return None
    return p.stdout.strip()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--external-input-root",type=Path,required=True)
    parser.add_argument("--require-checkouts",action="store_true")
    args=parser.parse_args()
    manifest=json.loads((PACKET/"verification_manifest.json").read_text())
    provenance=json.loads((PACKET/"input_provenance.json").read_text())
    actual={p.relative_to(PACKET).as_posix() for p in PACKET.rglob("*")
            if p.is_file() and p.name!="verification_manifest.json"}
    expected={entry["path"] for entry in manifest["files"]}
    assert len(expected)==len(manifest["files"])
    assert actual==expected,sorted(actual^expected)
    for entry in manifest["files"]:
        data=(PACKET/entry["path"]).read_bytes()
        assert len(data)==entry["bytes"],entry["path"]
        assert hashlib.sha256(data).hexdigest()==entry["sha256"],entry["path"]
    workflow=manifest["workflow"]
    data=(ROOT/workflow["path"]).read_bytes()
    assert len(data)==workflow["bytes"]
    assert hashlib.sha256(data).hexdigest()==workflow["sha256"]

    roots={"repository":ROOT,"external":args.external_input_root.resolve()}
    for entry in provenance["sources"]:
        data=(roots[entry["root"]]/entry["path"]).read_bytes()
        assert len(data)==entry["bytes"],entry["path"]
        assert blob(data)==entry["git_blob"],entry["path"]
        assert hashlib.sha256(data).hexdigest()==entry["sha256"],entry["path"]
    heads={name:checkout(path,args.require_checkouts) for name,path in roots.items()}
    if heads["external"] is not None:
        assert heads["external"]==provenance["external_input_commit"]
    if args.require_checkouts:
        p=subprocess.run(["git","-C",str(ROOT),"merge-base","--is-ancestor",
                          provenance["research_input_commit"],"HEAD"],
                         capture_output=True)
        assert p.returncode==0,"Declared research input is not an ancestor"
        p=subprocess.run([sys.executable,"-I","-B",
                          str(ROOT/"docs/maintenance/research_index.py"),"--check"],
                         cwd=ROOT,capture_output=True,text=True)
        assert p.returncode==0,(p.stdout,p.stderr)

    review=json.loads((PACKET/"reviews/final_thermal_envelope_review.json").read_text())
    assert review["decision"]=="ACCEPT AT THE STATED BOUNDED SCOPE; ZERO COMPLETION CREDIT"
    for name,binding in review["bindings"].items():
        data=(PACKET/name).read_bytes()
        assert len(data)==binding["bytes"],name
        assert hashlib.sha256(data).hexdigest()==binding["sha256"],name
    for name,binding in review["review_document_bindings"].items():
        data=(PACKET/"reviews"/name).read_bytes()
        assert len(data)==binding["bytes"],name
        assert hashlib.sha256(data).hexdigest()==binding["sha256"],name
    assert review["physical_scope"]["completion_credit"]==0
    assert manifest["new_completion_credit"]==0
    assert manifest["primary_exact_groups"]==4
    results=[]
    for replay in manifest["replays"]:
        command=[sys.executable,"-I","-B",str(PACKET/replay["program"])]
        command += [str(ROOT) if arg=="{repository_root}" else arg
                    for arg in replay.get("arguments",[])]
        p=subprocess.run(command,cwd=ROOT,capture_output=True,timeout=120)
        assert p.returncode==0,(replay["program"],p.stderr.decode())
        assert not p.stderr,(replay["program"],p.stderr.decode())
        expected_receipt=(PACKET/replay["receipt"]).read_bytes()
        assert p.stdout==expected_receipt,("receipt mismatch",replay["program"])
        results.append({"program":replay["program"],"status":"PASS",
                        "receipt_sha256":hashlib.sha256(p.stdout).hexdigest(),
                        "primary_groups":replay["primary_groups"]})
    assert sum(r["primary_groups"] for r in results)==4
    print(json.dumps({"status":"PASS","frozen_packet_files":len(actual),
                      "input_blobs":len(provenance["sources"]),
                      "primary_exact_groups":4,"new_completion_credit":0,
                      "checkouts":heads,"replays":results},indent=2,sort_keys=True))


if __name__=="__main__":
    main()
