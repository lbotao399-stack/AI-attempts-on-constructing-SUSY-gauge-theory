#!/usr/bin/env python3
"""Read-only packet replay: pinned sources, protected files, four exact CPU scripts."""
from pathlib import Path
import hashlib
import json
import platform
import subprocess
import sys

BASE=Path(__file__).resolve().parent
REPO=BASE.parents[2]


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


sources=json.loads((BASE/"sources.json").read_text())
for source in sources:
    raw=(BASE/source["local"]).read_bytes()
    assert git_blob(raw)==source["git_blob"],source["local"]
    assert hashlib.sha256(raw).hexdigest()==source["sha256"],source["local"]

protected=json.loads((BASE/"protected_inputs.json").read_text())
for item in protected:
    assert git_blob((REPO/item["path"]).read_bytes())==item["git_blob"],item["path"]

bindings=BASE/"review_bindings.json"
review_count=0
if bindings.exists():
    for item in json.loads(bindings.read_text()):
        assert sha(BASE/item["path"])==item["sha256"],item["path"]
        review_count+=1

before={str(p.relative_to(BASE)):sha(p) for p in BASE.rglob("*") if p.is_file()}
results=[]
for name in ("verify_covariance.py","verify_alignment.py",
             "verify_product_tail.py","verify_fractional_moment.py"):
    done=subprocess.run([sys.executable,"-I","-B",str(BASE/name)],
                        cwd=REPO,text=True,capture_output=True)
    if done.returncode:
        print(done.stdout,end="")
        print(done.stderr,end="",file=sys.stderr)
        raise SystemExit(done.returncode)
    result=json.loads(done.stdout)
    assert result["status"]=="PASS",name
    results.append({"program":name,"result":result})
after={str(p.relative_to(BASE)):sha(p) for p in BASE.rglob("*") if p.is_file()}
assert before==after,"a checker changed packet files"
for item in protected:
    assert git_blob((REPO/item["path"]).read_bytes())==item["git_blob"],item["path"]

print(json.dumps({
    "status":"PASS",
    "python":platform.python_version(),
    "source_files":len(sources),
    "protected_files":len(protected),
    "reviewed_file_bindings":review_count,
    "exact_cpu_programs":len(results),
    "results":results,
    "packet_writes":0,
    "gpu":False,
    "scope":"finite identities and source preservation; analytic claims are in the proofs"
},indent=2))
