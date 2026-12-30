#!/usr/bin/env python3
"""Check the #1655 registration proposal in memory.

Run python3 -I -B /path/to/verify.py /path/to/main-checkout
with both pinned commits present in that Git object store. This uses the
repository's validation API. It never applies a patch or renders a page.
"""
import difflib
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

BASE = "2132234d97c878a75827fbc268fe8642d228f42d"
PORT = "f16318c1a7f9c442db24e901d70bd5e6a54a14a5"
TASKS = "coordination/tasks.json"
HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode()


def main(root):
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", "-C", str(root), *args])

    require(Path(git("rev-parse", "--show-toplevel").decode().strip()).resolve() == root,
            "Expected the root of the input repository")
    git("diff", "--quiet", BASE, "--", "coordination")
    old = git("show", BASE + ":" + TASKS)
    require(old == (root / TASKS).read_bytes(), "Wrong input registry")
    entry_bytes = (HERE / "proposal.json").read_bytes()
    entry = json.loads(entry_bytes)
    require(encode(entry) == entry_bytes, "Unexpected serialization or repeated key")
    api = runpy.run_path(str(root / "coordination/manage.py"))
    project, assessment, doc, snapshot = api["read_inputs"](root)
    require(encode(doc) == old and len(doc["tasks"]) == 43, "Wrong base document")
    require(set(entry) == set(doc["tasks"][-1]), "Unexpected fields")
    require(entry["id"] == "overlap-formal-center-sector-20261230"
            and entry["issue_number"] == 1655 and entry["source_commit"] == BASE
            and entry["route"] == "adjoint_overlap" and entry["milestone"] == "D11"
            and entry["file_scope"] == ["n1/research/overlap_formal_center_sector_20261230/"],
            "Unexpected issue, pin, routing or scope")
    require({s["ref"] for s in entry["sources"]} == {BASE, PORT}, "Unexpected source pins")
    for source in entry["sources"]:
        require(set(source) == {"path", "ref"}, "Unexpected source fields")
        require(git("cat-file", "-t", source["ref"] + ":" + source["path"]) == b"blob\n",
                "Missing source " + source["path"])
    candidate = dict(doc, tasks=doc["tasks"] + [entry])
    api["validate"](project, assessment, candidate, snapshot, published=True)
    new = encode(candidate)
    expected = b"".join(difflib.diff_bytes(
        difflib.unified_diff, old.splitlines(True), new.splitlines(True),
        b"a/" + TASKS.encode(), b"b/" + TASKS.encode()))
    patch = HERE / "proposal.patch"
    require(patch.read_bytes() == expected, "Patch must only append the proposed task")
    git("apply", "--check", str(patch))
    git("diff", "--quiet", BASE, "--", "coordination")
    print(f"PASS published schema validation in memory, 43 -> {len(candidate['tasks'])} tasks")
    print(f"PASS {len(entry['sources'])} pinned source blobs and git apply --check")
    print("PASS coordination unchanged, no render or scientific certification")
    for name, raw in [("base", old), ("candidate", new), ("proposal.json", entry_bytes),
                      ("proposal.patch", expected)]:
        print(name, "sha256", hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -I -B verify.py /path/to/main-checkout")
    main(Path(sys.argv[1]).resolve())
