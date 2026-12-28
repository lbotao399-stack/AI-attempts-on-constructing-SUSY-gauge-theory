"""Replay the actual admitted finite overlap proof, no assumed gap or extra axioms."""
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from collections import OrderedDict
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent / "mass_gap_formal_20261227"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
BASE_COMMIT = "9e19ba08cd153ed53a93b72b2efd1639f97fd5e8"
BASE = "mass_gap_u01_finite_input_20261228"
PRIOR = OrderedDict([
    ("ActualSU2HaarU01.lean", ("0c82236f8882a90f1f14326ab4ca026fc9b0116d", 9)),
    ("ActualFiniteSU2OverlapU01.lean", ("9287938d111acdb9cd5f71a1e66870e27af6f243", 9)),
    ("ActualFiniteBerezinU01.lean", ("a17ec9e665d18b5a3c4c832287f7c82338a11e85", 5)),
    ("ActualMicroscopicRowsU01.lean", ("776e4b5eee2574ebde200013c83a5f74a5f8fc51", 10)),
    ("ActualU1FiniteInput.lean", ("588c1719fb16e80b1738a4a15a249bfc2afac79e", 6)),
])
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
MARK = "\n-- Explicit audit-only public helper reports; original proof bodies unchanged.\n"
TIMEOUT = int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800"))


def run(cwd, *args, env=None, input=None):
    p = subprocess.run(args, cwd=cwd, input=input, capture_output=True, timeout=TIMEOUT, env=env)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args} failed {p.returncode}\n{p.stdout.decode()}\n{p.stderr.decode()}")
    return p.stdout


def git_hash(root, content):
    return run(root, "git", "hash-object", "--stdin", input=content).decode().strip()


def audit_names(code):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", code):
        raise ValueError("forbidden trust token")
    namespaces = []
    declarations = set()
    theorems = set()
    prints = set()
    for line in code.splitlines():
        z = line.strip()
        m = re.fullmatch(r"namespace ([\w.]+)", z)
        if m:
            namespaces.append(m.group(1)); continue
        m = re.fullmatch(r"end ([\w.]+)", z)
        if m and namespaces and m.group(1) == namespaces[-1]:
            namespaces.pop(); continue
        m = re.match(r"(?:noncomputable )?(theorem|lemma|def) ([\w.']+)\b", z)
        if m:
            name = ".".join(namespaces + [m.group(2)])
            declarations.add(name)
            if m.group(1) in ("theorem", "lemma"):
                theorems.add(name)
            continue
        m = re.fullmatch(r"#print axioms ([\w.']+)", z)
        if m:
            name = m.group(1) if m.group(1).startswith("XuGap.") else ".".join(namespaces + [m.group(1)])
            if name in prints:
                raise ValueError(f"Duplicate report: {name}")
            prints.add(name)
    if not theorems <= prints <= declarations:
        raise ValueError(f"Missing/unknown audits: {theorems - prints} / {prints - declarations}")
    return prints


def source_inputs(root):
    packet = json.loads((HERE / "PINNED_AUDIT.json").read_text())
    result = OrderedDict()
    all_names = set()
    for filename, (blob, count) in PRIOR.items():
        path = f"n1/research/{BASE}/{filename}"
        data = run(root, "git", "show", f"{BASE_COMMIT}:{path}")
        if git_hash(root, data) != blob or (root/path).read_bytes() != data:
            raise ValueError(f"Prior exact dependency mismatch: {filename}")
        names = audit_names(data.decode())
        if len(names) != count or all_names & names:
            raise ValueError(filename)
        all_names |= names
        result[filename] = (data, names)
    for filename, record in packet.items():
        data = (HERE/filename).read_bytes()
        if git_hash(root, data) != record["public_blob"]:
            raise ValueError(f"Public source mismatch: {filename}")
        if record["additional_prints"]:
            s, sep, rest = data.decode().partition(MARK)
            if not sep or any(not l.startswith("#print axioms ") for l in rest.splitlines()):
                raise ValueError(f"Non-audit delta: {filename}")
            original = s.encode()
            if git_hash(root, original) != record["author_blob"]:
                original += b"\n"
            if git_hash(root, original) != record["author_blob"]:
                raise ValueError(f"Author proof body mismatch: {filename}")
            if len(rest.splitlines()) != record["additional_prints"]:
                raise ValueError(f"Audit-addition count: {filename}")
        elif git_hash(root, data) != record["author_blob"]:
            raise ValueError(f"Author exact source mismatch: {filename}")
        names = audit_names(data.decode())
        if names != set(record["declarations"]) or len(names) != record["author_prints"] + record["additional_prints"] or all_names & names:
            raise ValueError(f"Audit roster: {filename}")
        all_names |= names
        result[filename] = (data, names)
    if len(result) != 19 or len(all_names) != 227 or sum(len(v[1]) for k,v in result.items() if k in PRIOR) != 39:
        raise ValueError("Unexpected total")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=DEFAULT)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    root = HERE.parents[2]
    sources = source_inputs(root)
    print("PASS source pins and full audit roster: 19 modules, 39 prior + 188 new declarations.")
    if args.sources_only:
        return
    project = args.project.resolve()
    if "version 4.19.0," not in run(project, "lean", "--version").decode():
        raise ValueError("Lean version")
    manifest = json.loads((project/"lake-manifest.json").read_text())
    if [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("Mathlib pin")
    for p in manifest["packages"]:
        if run(project, "git", "-C", str(project/".lake/packages"/p["name"]), "rev-parse", "HEAD").decode().strip() != p["rev"]:
            raise ValueError(f"Unpinned dependency {p['name']}")
    with tempfile.TemporaryDirectory(prefix="u01-actual-gap-") as td:
        overlay = Path(td)
        folder = overlay/"XuGap"; folder.mkdir()
        # Include the pinned Mathlib packages, not original project .olean files.
        old = run(project, "lake", "env", "printenv", "LEAN_PATH").decode().strip()
        inherited = [str(p) for p in (project/".lake/packages").glob("*/.lake/build/lib/lean")]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(overlay)]+inherited))
        for filename, (data, expected) in sources.items():
            p = folder/filename; p.write_bytes(data)
            stdout = run(project,"lean","-j1","--trust=0","-R",str(overlay),"-o",str(p.with_suffix(".olean")),str(p),env=env).decode()
            actual = set()
            for line in re.sub(r"\n[ \t]+", " ", stdout).splitlines():
                m = AUDIT.fullmatch(line)
                if not m:
                    raise ValueError(f"Unexpected compiler output {line}")
                name, axioms = m.groups()
                if name in actual or not set(axioms.split(", ") if axioms else []) <= ALLOWED:
                    raise ValueError(line)
                actual.add(name)
            if actual != expected:
                raise ValueError(f"Report mismatch: {filename}")
            print(f"{filename}: {len(actual)} checked")
    print("PASS 227 trust-zero public theorem reports; standard axioms only.")

if __name__ == "__main__":
    main()
