"""Offline replay. Extra --sources verifies local Git objects and sixteen exact packets and the November PDF."""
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
TESTS = ["check_tree.py", "check_noise.py", "check_terminal.py"]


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
    repo, donor, pzip, lzip, wzip, fzip, tzip, uzip, mzip, rzip, ozip, vzip, hzip, szip, gzip, pairszip, additivezip, inheritedzip, pdf = [Path(p).resolve() for p in roots]
    g = PINS["git"]
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        git(scratch, "init", "-q", "--bare")
        objects = git(repo, "rev-parse", "--path-format=absolute", "--git-path", "objects")
        (scratch/"objects/info/alternates").write_text(objects+"\n")
        # Establish the known base as reachable in this private bare repository.
        # No ancestor traversal beyond that base is necessary or desired.
        base = g["main"]["commit"]
        (scratch/"shallow").write_text(base+"\n")
        git(scratch,"update-ref","refs/heads/base",base)
        for key, path in [("first", pzip), ("second", lzip), ("third", wzip),
                          ("flat", fzip), ("topology", tzip), ("winding", uzip), ("marked", mzip),
                          ("resonant", rzip), ("odd", ozip), ("rows", vzip), ("hard", hzip), ("seed", szip), ("guard", gzip), ("pairs", pairszip), ("additive", additivezip), ("inherited", inheritedzip)]:
            meta = g[key]
            assert sha256(path.read_bytes()).hexdigest() == meta["sha256"]
            with ZipFile(path) as z:
                bundle, = [q for q in z.namelist() if q.endswith(".bundle")]
                packet = scratch / (key+".bundle")
                packet.write_bytes(z.read(bundle))
                git(scratch, "bundle", "verify", packet)
                git(scratch, "bundle", "unbundle", packet)
                for name, obj in meta["blobs"].items():
                    raw = run("git", "cat-file", "blob", obj, cwd=scratch)
                    if key == "flat":
                        assert json.loads(z.read("handoff.json"))["files"][name]["sha256"] == sha256(raw).hexdigest()
                    else:
                        assert z.read(name) == raw
            assert git(scratch,"rev-parse",meta["commit"]+"^") == base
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
        nov = PINS["november"]
        assert sha256(pdf.read_bytes()).hexdigest() == nov["sha256"]
        assert git(scratch, "hash-object", pdf) == nov["blob"]
        print("November manuscript", nov["blob"], nov["sha256"])
    print("Source pins, #907 inputs, prior ZIPs and incremental bundles verified")


def check_lean():
    rev = run("lean", "--githash").decode().strip()
    assert rev == PINS["tools"]["lean419"]
    print(run("lean","--version").decode().strip(), rev)
    for src in ["Tree.lean", "Noise.lean", "Budget.lean", "Audit.lean"]:
        text = (HERE/src).read_text()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text)
    theorems = []
    for src in ("Tree.lean", "Noise.lean", "Budget.lean"):
        scopes = []
        for line in (HERE/src).read_text().splitlines():
            if line.startswith("namespace "):
                scopes.append(line.split()[1])
            elif line.startswith("end "):
                assert scopes.pop() == line.split()[1]
            elif line.startswith("theorem "):
                theorems.append(".".join(scopes+[line.split()[1]]))
        assert not scopes
    with TemporaryDirectory() as td:
        env = dict(os.environ, LEAN_PATH=td)
        flags = ["lean","-DwarningAsError=true"]
        for name in ["Tree","Noise","Budget"]:
            assert run(*flags,"-o",Path(td)/(name+".olean"),name+".lean",env=env) == b""
            print(*flags,"-o <temp>/"+name+".olean", name+".lean OK")
        audit = run(*flags,"Audit.lean",env=env)
        assert audit == (HERE/"axioms419.txt").read_bytes()
    used, seen = set(), []
    for line in audit.decode().splitlines():
        m = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", line)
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
    parser.add_argument("--sources", nargs=19, metavar=("REPO","DONOR","PFZIP","LOWZIP","WORDZIP","FLATZIP","TOPZIP","WINDZIP","MARKZIP","RESZIP","ODDZIP","ROWSZIP","HARDZIP","SEEDZIP","GUARDZIP","PAIRSZIP","ADDITIVEZIP","INHERITEDZIP","PDF"))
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
