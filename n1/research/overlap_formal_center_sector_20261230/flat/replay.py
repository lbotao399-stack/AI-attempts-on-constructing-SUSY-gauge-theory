"""Offline verification, with optional git and disposable port source checks."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import mpmath
import sympy

HERE = Path(__file__).resolve().parent


def run(*args, env=None):
    return subprocess.run(args, cwd=HERE, env=env, check=True,
                          stdout=subprocess.PIPE).stdout


def compare(actual, expected, description):
    if actual != expected:
        raise RuntimeError(f"{description}: mismatch between {actual!r} and {expected!r}")


def check_sources(paths):
    pins = json.loads((HERE/"pins.json").read_text())
    for name, root in zip(("main", "port", "donor"), paths):
        item = pins[name]
        rev = item["commit"]
        tree = run("git", "-C", root, "rev-parse", rev+"^{tree}").decode().strip()
        compare(tree, item["tree"], name)
        for path, blob in item["blobs"].items():
            spec = rev+":"+path
            compare(run("git", "-C", root, "rev-parse", spec).decode().strip(), blob, spec)
            raw = run("git", "-C", root, "cat-file", "blob", spec)
            compare(run_hash(raw), blob, spec)
        print(name, rev, "tree", tree, "verified blobs", len(item["blobs"]))
    for path, digest in pins["assembled_sha256"].items():
        compare(sha256((paths[-1]/path).read_bytes()).hexdigest(), digest, path)
    dep = json.loads((paths[-1]/"lake-manifest.json").read_text())["packages"]
    compare([j["rev"] for j in dep if j["name"]=="mathlib"],
            ["81a5d257c8e410db227a6665ed08f64fea08e997"], "Mathlib")
    compare((paths[-1]/"lean-toolchain").read_text().strip(),
            "leanprover/lean4:v4.32.0", "port toolchain")
    print("assembled SHA256 matches", len(pins["assembled_sha256"]),
          "including 4.32.0 manifest (read only)")


def run_hash(data):
    return subprocess.run(("git","hash-object","--stdin"), input=data,
                          stdout=subprocess.PIPE, check=True).stdout.decode().strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources", nargs=4, type=Path,
                        metavar=("MAIN","PORT","DONOR","ASSEMBLED"))
    args = parser.parse_args()
    if args.sources:
        check_sources([x.resolve() for x in args.sources])
    print("Python", sys.version.split()[0], "SymPy", sympy.__version__,
          "mpmath", mpmath.__version__)
    compare((sympy.__version__, mpmath.__version__), ("1.14.0","1.3.0"), "Python dependencies")
    version = run("lean","--version").decode().strip()
    print(version)
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise RuntimeError("Lean 4.19.0 release required")
    with tempfile.TemporaryDirectory() as tmp:
        audit = b""
        for unit in ("FlatOperator","FlatClasses"):
            text = (HERE/(unit+".lean")).read_text()
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text):
                raise RuntimeError("unexpected proof escape or added assumption")
            print("LEAN_PATH=<tmp> lean -DwarningAsError=true -o <tmp>/"+unit+".olean "+unit+".lean")
            audit += run("lean","-DwarningAsError=true","-o",Path(tmp)/(unit+".olean"),
                         unit+".lean",env=dict(os.environ,LEAN_PATH=tmp))
        compare(audit, (HERE/"axioms.txt").read_bytes(), "Lean axiom audit")
        lines = audit.decode().splitlines()
        compare(len(lines), 27, "theorem count")
        for line in lines:
            if not line.endswith(("does not depend on any axioms", "[propext]",
                                  "[propext, Quot.sound]")):
                raise RuntimeError(line)
        print("verified",len(lines),"axiom reports, at most propext and Quot.sound")
    print("python3 -I -B check_flat.py", flush=True)
    exact = run(sys.executable, "-I", "-B", "check_flat.py")
    compare(exact,(HERE/"exact.json").read_bytes(),"exact output")
    print("exact.json SHA256",sha256(exact).hexdigest())
    print("all finite checks passed")


if __name__ == "__main__":
    main()
