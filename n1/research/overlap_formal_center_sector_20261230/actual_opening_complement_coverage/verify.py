"""Exact ancillary checks, independent of Lean's module builds."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import subprocess
import sys

import runpy
replay = runpy.run_path(str(Path(__file__).resolve().with_name("replay.py")))
blob, digest, check, PIN, HERE = (replay[k] for k in ("blob","digest","check","PIN","HERE"))

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--base",type=Path,default=HERE.parents[3])
base = parser.parse_args().base
extra = json.loads((HERE/"precedents.json").read_bytes())
files = PIN["main_files"] | extra
for f,ref in files.items():
    b = (base/f).read_bytes()
    check(ref == dict(blob=blob(b),sha256=digest(b)),f)
print("main and supplemental source pins",len(files),PIN["base"]["commit"])
log = (HERE/"replay.txt").read_text()
check(log.endswith("PASS full\n"),"incomplete replay")
check("pins SHA256 "+digest((HERE/"pins.json").read_bytes()) in log,"pins")
for stem in ("Checker","Payment"):
    path=HERE/(stem+".lean")
    names=re.findall(r"^(?:private )?(?:theorem|lemma) (\w+)",path.read_text(),re.M)
    line=f"compiled {stem} {digest(path.read_bytes())} audits {len(names)}"
    check(line in log,line)
    for name in names:
        check("'Complement1655."+name+"'" in log,name)
    print(line)
for stem in ("bloch","coercivity","rough","joint"):
    path=HERE/(stem+"_checks.py")
    print("python3 -I -B",path.name,"SHA256",sha256(path.read_bytes()).hexdigest(),flush=True)
    subprocess.run([sys.executable,"-I","-B",path.name],cwd=HERE,check=True)
print("PASS ancillary")
