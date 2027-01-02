"""Check evidence coverage and source identity, independently of proof review."""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha1, sha256
from pathlib import Path
import posixpath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import score

BASE = "d1e63084f971fce72d36a2dd15ac4a5352b6605c"
PROOFS = ROOT / "proofs"
SOURCE = "sources.md"
LINK = re.compile(r"\[([^\]]+)\]\(([^\s)]+)\)")


def inventory():
    inputs, local, remote = (defaultdict(list) for _ in range(3))
    paths = set(p.name for p in PROOFS.glob("*.md")) - {SOURCE}
    for key in sorted(paths):
        for label, dest in LINK.findall((PROOFS / key).read_text()):
            label = " ".join(label.split())
            if "://" in dest:
                score.require(False,
                              f"{key} has an external URL {dest}; all proof inputs must be in-repository")
            dest = dest.partition("#")[0]
            # Expressions such as the LaTeX operator [S](g) are not links.
            if dest.endswith(".py"):
                test = (PROOFS / dest).resolve()
                score.require(test.parent == ROOT / "checks" and test.is_file(),
                              f"{key} unresolved check {dest}")
                continue
            if not dest.endswith((".md", ".lean")):
                continue
            target = posixpath.normpath("n1/su3/proofs/" + dest)
            if target == "n1/su3/CONTRACT.md":
                continue  # Pinned by score.catalog on every receipt.
            if target.startswith("n1/su3/proofs/"):
                name = target.removeprefix("n1/su3/proofs/")
                score.require(name in paths | {SOURCE}, f"{key} cannot resolve {name}")
                if name != SOURCE:
                    local[key].append(name)
            else:
                score.require(target.startswith(("n1/research/", "n1/milestones/")),
                              f"unexpected source {target}")
                inputs[target].append((key, label))
    return paths, local, inputs, remote


def tree():
    raw = subprocess.check_output(
        ["git", "ls-tree", "--full-tree", "-r", BASE, "--", "n1"], cwd=ROOT.parents[1],
        text=True)
    return {name: head.split()[2] for head, name in
            (row.split("\t", 1) for row in raw.splitlines())}


def verify_source(file, path, blob, digest, refs):
    data = file.read_bytes()
    score.require(sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == blob
                  and sha256(data).hexdigest() == digest, f"changed evidence {path}")
    sections = set(re.findall(r"^##\s+(\d+)", data.decode(), re.MULTILINE))
    for key, label in refs:
        for start, stop in re.findall(r"§§?\s*(\d+)(?:[–−-](\d+))?", label):
            for num in range(int(start), int(stop or start)+1):
                score.require(str(num) in sections, f"{key} missing section {num} in {path}")


def register(inputs, remote, blobs=None, folder=None, pins=None):
    # The register contains no source text. It can also be checked without Git.
    rows = ["# External source register", "",
            f"The repository snapshot is `{BASE}`.",
            "The two identifiers beside each file are its Git blob and SHA-256.",
            "The following lines list the local use and link text. A citation",
            "may identify a comparison, a domain or a borrowed estimate.",
            "See the argument at each use for its role and hypotheses.",
            "No grade follows from a matching digest.", "",
            "## Manuscripts", "",
            "None. All pure-gauge, cell-repair and running inputs are reproduced and pinned in repository below."]
    for url, uses in sorted(remote.items()):
        rows.extend(["", f"- [{', '.join(k for k, _ in uses)}]({url})"])
    rows.extend(["", "## Local checks", "", "The following SHA-256 values record",
                 "the regression sources at assembly.", "", "```text"])
    for path in sorted((ROOT / "checks").glob("*.py")):
        rows.append(f"{score.digest(path)}  checks/{path.name}")
    rows.extend(["```", "", "## Repository files", "", "```text"])
    for path, uses in sorted(inputs.items()):
        if pins is None:
            score.require(folder is not None and blobs is not None, "need the source tree")
            blob = blobs[path]
            digest = score.digest(folder / path)
        else:
            blob, digest = pins[path]
        if blobs is not None:
            score.require(blobs.get(path) == blob, f"baseline mismatch on {path}")
        if folder is not None:
            verify_source(folder / path, path, blob, digest, uses)
        rows.append(f"{blob} {digest} {path}")
        for key, label in uses:
            rows.append(f"    {key}  {label}")
    rows.extend(["```", ""])
    return "\n".join(rows)


def bindings(paths, local, print_order):
    weights, _ = score.catalog()
    subs = score.load("submissions.json")
    score.evaluate(weights, subs, score.load("decisions.json"))
    score.require(subs.keys() == weights.keys(), "the full submission is required")
    uses = defaultdict(set)
    closure = {}

    def visit(key):
        if key not in closure:
            entry = subs[key]
            evidence = set(entry["files"])
            for file in evidence:
                uses[file].add(key)
            for prior in entry["requires"]:
                evidence.update(visit(prior))
            closure[key] = evidence
        return closure[key]

    score.require(visit("F10") == paths | {SOURCE}, "orphan proof or stale file")
    for key, links in local.items():
        for gate in uses[key]:
            missing = set(links) - closure[gate]
            score.require(not missing, f"unbound link in {gate} {key}: {missing}")
    if print_order:
        for key in closure:
            print(key, " ".join(subs[key]["requires"]))
    print(f"{len(closure)} leaves in dependency order, {len(uses)} bound files, "
          f"{sum(map(len, local.values()))} resolved local proof links")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=Path, help="directory containing the baseline n1")
    parser.add_argument("--git", action="store_true", help="check IDs against the baseline Git tree")
    parser.add_argument("--order", action="store_true", help="print a topological order")
    args = parser.parse_args()
    paths, local, inputs, remote = inventory()
    bindings(paths, local, args.order)
    stored = (PROOFS / SOURCE).read_text()
    lines = re.findall(r"^([a-f0-9]{40}) ([a-f0-9]{64}) (\S+)$", stored, re.MULTILINE)
    pins = {path: (blob, digest) for blob, digest, path in lines}
    score.require(len(lines) == len(pins) == len(inputs) and pins.keys() == inputs.keys(),
                  "source set mismatch")
    observed = register(inputs, remote, tree() if args.git else None, args.tree, pins)
    score.require(observed == stored, "citation record mismatch")
    print(f"{len(inputs)} repository files, {sum(map(len, inputs.values()))} citations, "
          f"{len(remote)} external PDF locations")
    if args.git:
        print("Baseline Git tree matches")
    if args.tree:
        print("Source bytes and cited numbered section headings match")
    print("These checks cover source identity and explicit links, not mathematical validity.")


if __name__ == "__main__":
    main()
