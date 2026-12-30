#!/usr/bin/env python3
"""Compile the theorems named in paper/claims.json and write receipt.json.

  python3 -I formal/receipt.py DIRECTORY     (a directory made by setup.sh)

The project tree must equal the tree assembled from this repository. Every named theorem is
compiled and its axioms are read from Lean. The build, audit and second-kernel fields stay false
until the target theorem itself is proved, so partial results earn no verification points.
"""
import filecmp, json, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "paper")]
import port, score

LEAN = ("*.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")


def sources(root):
    out = subprocess.run(["find", str(root), "-name", ".lake", "-prune", "-o", "-type", "f", "-print"],
                         check=True, capture_output=True, text=True).stdout.split("\n")
    return {str(Path(p).relative_to(root)) for p in out if p and any(Path(p).match(g) for g in LEAN)}


def same_tree(root):
    """Differences between the project tree and the tree assembled from this repository."""
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        fresh = Path(tmp) / "tree"
        port.assemble(root / "upstream", fresh)
        a, b = sources(fresh), sources(root / "project")
        return sorted(a ^ b) + [n for n in sorted(a & b)
                                if not filecmp.cmp(fresh / n, root / "project" / n, shallow=False)]


def statement(root, env):
    """What a reader must know to read the target, and the tests of its definitions."""
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root / "project", env=env,
                          check=True, capture_output=True, text=True).stdout.strip()
    out = subprocess.run(["lean", str(HERE / "Statement.lean")], cwd=root / "project",
                         env=dict(env, LEAN_PATH=path), capture_output=True, text=True)
    defs = [l.split()[1:] for l in out.stdout.splitlines() if l.startswith("DEF ")]
    tests = dict(re.findall(r"^TEST (\S+) \[(.*)\]$", out.stdout, re.M))
    if out.returncode or not defs:
        sys.exit("statement audit failed: " + out.stdout[-2000:])
    foreign = [n for n, module, *_ in defs if not module.startswith("Paper.")]
    if foreign:
        sys.exit(f"the target uses definitions of the ported proof: {foreign}")
    entries = set(re.findall(r"`([\w.]+)`", "".join(
        l.split("|")[1] for l in (HERE.parent / "paper/dictionary.md").read_text().splitlines() if l.startswith("| `"))))
    names = {n.removeprefix("Paper.") for n, *_ in defs}
    if entries - names:
        sys.exit(f"dictionary entries without a definition: {sorted(entries - names)}")
    return {"compiled": True, "definitions": len(defs), "lines": sum(int(b) - int(a) + 1 for _, _, a, b, _ in defs),
            "undocumented": sorted(n for n, *_, doc in defs if doc != "true" or n.removeprefix("Paper.") not in entries),
            "tests": sum(set(re.split(r",\s*", ax)) <= score.AXIOMS | {""} for ax in tests.values())}


def main():
    root = Path(sys.argv[1]).resolve()
    project = root / "project"
    differ = same_tree(root)
    if differ:
        sys.exit("project tree differs from the repository: " + ", ".join(differ[:5]))
    env = dict(os.environ, ELAN_HOME=str(root / "elan"), LEAN_NUM_THREADS=os.environ.get("THREADS", "64"),
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}")
    claims = json.loads((HERE.parent / "paper/claims.json").read_text())
    named = {t: s["lean"]["module"] for s in claims["steps"] if s["lean"] for t in s["lean"]["theorems"]}
    target = claims["target"]
    modules = sorted(set(named.values()) | {target["module"], target["tests"]})
    built = subprocess.run(["lake", "build", *modules], cwd=project, env=env, capture_output=True, text=True)
    if built.returncode:
        sys.exit(built.stdout[-3000:])
    audit = root / "Audit.lean"
    audit.write_text("".join(f"import {m}\n" for m in modules) + "".join(f"#print axioms {t}\n" for t in named))
    out = subprocess.run(["lake", "env", "lean", str(audit)], cwd=project, env=env, capture_output=True, text=True)
    text = re.sub(r"\s+", " ", out.stdout)
    found = {t: re.split(r",\s*", ax) for t, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
    found |= {t: [] for t in re.findall(r"'([^']+)' does not depend on any axioms", text)}
    if out.returncode or set(found) != set(named):
        sys.exit("audit failed: " + out.stdout[-2000:])
    bad = {t: ax for t, ax in found.items() if not set(ax) <= score.AXIOMS}
    if bad:
        sys.exit(f"unexpected axioms: {bad}")
    receipt = {"source": score.formal_digest(), "theorems": found, "statement": statement(root, env),
               "clean_build": False, "axiom_audit": False, "second_kernel": False}
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=1) + "\n")
    print(json.dumps({k: receipt[k] for k in ("theorems", "statement")}, indent=1))


if __name__ == "__main__":
    main()
