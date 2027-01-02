#!/usr/bin/env python3
"""Export the same roots as check_closure.py and run a separate kernel.

Usage: python3 -I -B paper/check_export.py DIRECTORY EXPORTER_SOURCE CHECKER
DIRECTORY is made by formal/setup.sh. EXPORTER_SOURCE is a clean git checkout
of lean4export at the pin below. CHECKER is either the official 4.35.0 release
archive or its darwin_aarch64 con-ron executable. See verification.md.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_closure import roots, score
from check_november import pinned, prepare, require
from check_release import LEAN_COMMIT

EXPORTER = "4e7915201d3f9f04470d9eae002fa695f7cdc589"
MAC_CHECKER = "ea4213f72b8c124c1fe1802ae85a16fe60f6cdd73c3ede7bd38d07fdbab924b8"
# GitHub's Darwin release digest and the two Linux release digests in
# tools/setup-linux at the pinned November revision.
ARCHIVES = {
    "c0c6f34f35ba1dcc5c4a5fd106fefab9eb5e8469712624dd2c868d51b63177c2": "darwin_aarch64",
    "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d": "linux",
    "c8f0f8a3920e839718b1343e6781fd80a3e9b1024fbcd7078eb30f54e806b028": "linux_aarch64",
}
# Request Lean's primitives explicitly as in the published verification.
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam""".split()


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def checker(source, work):
    sha = digest(source)
    if sha == MAC_CHECKER:
        return source
    require(sha in ARCHIVES, "expected a pinned Lean 4.35.0 archive or the pinned Mac checker")
    member = f"lean-4.35.0-{ARCHIVES[sha]}/bin/con-ron"
    binary = work / "con-ron"
    with binary.open("xb") as out:
        subprocess.run(["tar", "-xOf", source, member], check=True, stdout=out)
    if ARCHIVES[sha] == "darwin_aarch64":
        require(digest(binary) == MAC_CHECKER, "wrong con-ron build")
    binary.chmod(0o500)
    return binary


def inspect(path, goals):
    """Read names as tuples. A literal dot in a component is not a separator."""
    target = "Paper.SuperYangMills"
    wanted = {tuple(n.split(".")): "def" if n == target else "thm" for _, n in goals}
    allowed = {tuple(a.split(".")) for a in score.AXIOMS}
    names = {0: ()}
    found, axioms = set(), set()
    records = 0
    with path.open("rb") as f:
        meta = json.loads(f.readline(65536))["meta"]
        require(meta["lean"]["githash"] == LEAN_COMMIT and meta["format"]["version"] == "3.1.0" and
                meta["exporter"] == {"name": "lean4export", "version": "3.1.0"}, "wrong exporter metadata")
        for line in f:
            # Version 3.1.0 writes compact, key-sorted JSON. Expressions and
            # universes go to the checker without being stored here.
            if line.startswith(b'{"in":'):
                rec = json.loads(line)
                part = rec.get("str", rec.get("num"))
                names[rec["in"]] = names[part["pre"]] + (part.get("str", part.get("i")),)
            elif line.startswith((b'{"thm":', b'{"def":', b'{"axiom":', b'{"opaque":')):
                (kind, rec), = json.loads(line).items()
                records += 1
                name = names[rec["name"]]
                if kind == "axiom":
                    require(name in allowed, f"unexpected axiom: {name}")
                    axioms.add(name)
                if name in wanted:
                    require(kind == wanted[name] and "value" in rec and name not in found,
                            f"wrong kind, missing body or repeated root: {name}")
                    found.add(name)
            elif line.startswith((b'{"inductive":', b'{"quot":')):
                records += 1
    require(found == set(wanted), f"missing roots: {set(wanted)-found}")
    require(axioms == allowed, "unexpected axiom list")
    print(f"Found {len(found)} roots with bodies, {records} records, axioms {sorted(score.AXIOMS)}", flush=True)
    return records


def verify_export(work, check, goals, prefix, directory, env):
    modules = sorted({m for m, _ in goals})
    print("con-ron SHA-256", digest(check), flush=True)
    path = work / "selected.ndjson"
    args = [*prefix, *modules, "--", *(n for _, n in goals),
            *sorted(score.AXIOMS), *PRIMITIVES]
    with path.open("xb") as out:
        result = subprocess.run(args, cwd=directory, env=env, stdout=out,
                                stderr=subprocess.PIPE, text=True)
    require(result.returncode == 0 and not result.stderr.strip(),
            f"export exited {result.returncode}: {result.stderr[-2000:]}")
    path.chmod(0o400)
    before = digest(path)
    print(f"Export {path.stat().st_size} bytes, SHA-256 {before}", flush=True)
    records = inspect(path, goals)
    result = subprocess.run([check, "--verified", "--jobs=1", path], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    require(re.search(rf"^con-ron: accepted {records} declarations \(--verified\)$",
                      result.stdout, re.M), "no matching verified verdict")
    require(digest(path) == before, "export changed during verification")


def run(root, source, binary, all_steps=False):
    pin, command = prepare(root)
    pinned(source, EXPORTER)
    require((source / "lean-toolchain").read_text().strip() == pin["lean"], "wrong exporter toolchain")
    env = dict(os.environ, ELAN_HOME=str(root / "elan"),
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "1"))
    subprocess.run(["lake", "build", "lean4export"], cwd=source, env=env, check=True)
    pinned(source, EXPORTER)
    exporter = source / ".lake/build/bin/lean4export"
    goals = roots(all_steps)
    modules = sorted({m for m, _ in goals})
    command("lake", "build", *modules)
    with tempfile.TemporaryDirectory(dir=root) as directory:
        work = Path(directory)
        check = checker(binary, work)
        verify_export(work, check, goals, ["lake", "env", exporter], root / "project", env)
        print("PASS selected declarations only. The target is a definition.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("directory", "exporter", "checker"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--all-steps", action="store_true", help="also attempt the unverified ports")
    a = parser.parse_args()
    run(a.directory.resolve(), a.exporter.resolve(), a.checker.resolve(), a.all_steps)
