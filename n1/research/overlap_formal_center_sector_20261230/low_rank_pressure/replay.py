"""Offline replay. Extra --sources verifies local Git objects and two exact input packets."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import sympy

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_text())
TESTS = ["check_depth.py", "check_counts.py", "check_minor.py"]


def run(*args, cwd=HERE, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        p.check_returncode()
    return p.stdout


def git(root, *args):
    return run("git", *args, cwd=root).decode().strip()


def check_sources(roots):
    repo, donor, pzip, lzip = [Path(p).resolve() for p in roots]
    g = PINS["git"]
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        git(scratch, "init", "-q", "--bare")
        objects = git(repo, "rev-parse", "--path-format=absolute", "--git-path", "objects")
        (scratch/"objects/info/alternates").write_text(objects+"\n")
        for key, path in [("first", pzip), ("second", lzip)]:
            meta = g[key]
            assert sha256(path.read_bytes()).hexdigest() == meta["sha256"]
            with ZipFile(path) as z:
                bundle, = [q for q in z.namelist() if q.endswith(".bundle")]
                packet = scratch / (key+".bundle")
                packet.write_bytes(z.read(bundle))
                git(scratch, "bundle", "verify", packet)
                git(scratch, "bundle", "unbundle", packet)
                for name, obj in meta["blobs"].items():
                    assert z.read(name) == run("git", "cat-file", "blob", obj, cwd=scratch)
            assert git(scratch, "rev-parse", meta["commit"]+":"+meta["path"]) == meta["lane_tree"]
        for name, meta in sorted(g.items()):
            tree = donor if name == "donor" else scratch
            ref = meta["commit"]
            assert git(tree,"rev-parse",ref+"^{tree}") == meta["tree"]
            for filename, obj in sorted(meta["blobs"].items()):
                assert git(tree, "rev-parse", ref+":"+filename) == obj, filename
            print("Git", name, ref, meta["tree"], len(meta["blobs"]), "blobs")
        d11 = "n1/research/overlap_d11_nonexact_center_flux_20261226/pins.json"
        old = json.loads(git(scratch, "show", g["main"]["commit"]+":"+d11))
        assert g["907-input"]["commit"] == old["commit"]
        assert g["907-input"]["blobs"] == old["inputs"]
        assert old["donor"]["commit"] == g["donor"]["commit"]
        for path, obj in old["donor"]["blobs"].items():
            assert g["donor"]["blobs"][path] == obj
        ref = g["donor"]["commit"]
        assert git(donor, "show", ref+":lean-toolchain").endswith("v"+PINS["tools"]["donorLean"])
        deps = json.loads(git(donor, "show", ref+":lake-manifest.json"))["packages"]
        dep, = [p for p in deps if p["name"] == "mathlib"]
        assert dep["rev"] == PINS["tools"]["donorMathlib"]
    print("Source pins, #907 inputs, prior ZIPs and incremental bundles verified")


def check_lean():
    rev = run("lean", "--githash").decode().strip()
    assert rev == PINS["tools"]["lean419"]
    print(run("lean","--version").decode().strip(), rev)
    for src in ["Pressure.lean","Audit.lean"]:
        text = (HERE/src).read_text()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text)
    theorems = re.findall(r"^theorem (\w+)", (HERE/"Pressure.lean").read_text(), re.M)
    with TemporaryDirectory() as td:
        env = dict(os.environ, LEAN_PATH=td)
        flags = ["lean","-DwarningAsError=true"]
        assert run(*flags,"-o",Path(td)/"Pressure.olean","Pressure.lean",env=env) == b""
        print(*flags,"-o <temp>/Pressure.olean Pressure.lean OK")
        audit = run(*flags,"Audit.lean",env=env)
        assert audit == (HERE/"axioms419.txt").read_bytes()
    used, seen = set(), []
    for line in audit.decode().splitlines():
        m = re.fullmatch(r"'RankPressure\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", line)
        assert m, line
        seen.append(m[1])
        if m[2]:
            used.update(m[2].split(", "))
    assert seen == theorems
    assert used <= {"propext","Quot.sound","Classical.choice"}
    print(*flags,"Audit.lean",len(seen),"theorems",sorted(used),"byte match axioms419.txt")


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources", nargs=4, metavar=("REPO","DONOR","PFZIP","LOWZIP"))
    args = parser.parse_args()
    print("Python",platform.python_version(),"SymPy",sympy.__version__)
    assert sympy.__version__ == PINS["tools"]["sympy"]
    if args.sources:
        check_sources(args.sources)
    check_lean()
    expected = json.loads((HERE/"exact.json").read_text())
    assert sorted(expected) == sorted(TESTS)
    for name in TESTS:
        out = run(sys.executable,"-I","-B","-W","error",name)
        assert out == (json.dumps(expected[name], sort_keys=True, separators=(",",":"))+"\n").encode()
        print("python3 -I -B -W error",name,"byte match SHA256",sha256(out).hexdigest())
    print("PASS finite proof and exact tests. Analytic bounds require separate review.")


if __name__ == "__main__":
    main()
