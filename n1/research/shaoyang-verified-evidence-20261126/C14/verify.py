#!/usr/bin/env python3
"""Replay package C14 checks offline. Pass --thermal to run the full CPU stencil."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
VENDOR = ROOT / "vendor/stage30_verify_axial_mass.py"
PINS = {
    "sha256": "705655aeea8cd7b5c62ff76c16dd80a7d586e5d805fbdfec870f4ceba9787fd4",
    "git_blob": "98ab8814d74c0a14eba741e7694fc76fab12c72a",
}
docs = {
    "c14_adjoint_flat_pfaffian_sign.md": "2500 exact symbol checks, even thermal zero, 6/486 center faces",
    "c14_finite_positive_ball_mass.md": "523/324000 20737/2592 3087/665500000000 -3829.246155",
    "c14_low_pfaffian_orientation.md": "[1, 0, -1, 0, -1, 0, 1] direct Pf, nonzero complement, and orientation reversal verified",
    "c14_negative_sign_crossing_gate.md": "5/65536 1/2592",
    "c14_sharper_spectral_flow_gate.md": "5/65536 1/2592 1/128",
    "c14_signed_local_mass_insertion.md": "11/30 all 4 hole degrees passed",
    "c14_signed_two_time_mass_insertions.md": "-2/337 -60/337 weighted bound holds",
}
env = os.environ | {"OPENBLAS_NUM_THREADS":"1", "PYTHONDONTWRITEBYTECODE":"1"}

def run(*args, input=None):
    return subprocess.run([sys.executable, *args], cwd=ROOT, env=env, check=True,
                          input=input, stdout=subprocess.PIPE, text=True).stdout

def compare_thermal(got, archived):
    # Check lines and discrete identity checks strictly; numerical diagnostics
    # can vary at the last rounded digit on another BLAS or CPU.
    a,b=got.splitlines(),archived.splitlines()
    assert len(a)==len(b)==7
    for x,y in zip(a,b):
        if "g0 observed" not in x:
            assert x==y
            continue
        x1,x2=x.split("g0 observed ")
        y1,y2=y.split("g0 observed ")
        assert x1==y1
        xs=x2.replace("oriented logPf ", "").split()
        ys=y2.replace("oriented logPf ", "").split()
        assert len(xs)==len(ys)==4
        assert all(abs(float(u)-float(v))<=1e-8 for u,v in zip(xs,ys))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--thermal",action="store_true")
    args=ap.parse_args()
    data=VENDOR.read_bytes()
    assert hashlib.sha256(data).hexdigest()==PINS["sha256"]
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==PINS["git_blob"]
    print("PASS pinned Stage30 sha256 and Git blob", flush=True)
    for path,answer in docs.items():
        py=re.findall(r"^(~~~|\x60{3})python\n(.*?)^\1[ \t]*$",
                      (ROOT/path).read_text(), re.MULTILINE|re.DOTALL)
        assert len(py)==1,(path,len(py))
        assert run("-",input=py[0][1]).strip()==answer,path
        print(f"PASS {path}: {answer}", flush=True)
    assert run("c14_haar_ball_center_average.py")==(ROOT/"c14_haar_ball_center_average.log").read_text()
    print("PASS outward exact two-cap and center incidence log", flush=True)
    if args.thermal:
        got=run("c14_stage30_gapped_thermal_replay.py")
        compare_thermal(got,(ROOT/"c14_stage30_gapped_thermal_replay.log").read_text())
        print("PASS certified 108 temporal columns and 12 oriented full Pfaffians; transformed diagnostics match archive", flush=True)

if __name__ == "__main__":
    main()
