#!/usr/bin/env python3
"""Measure how much of each open PR is already present in main by content (MT-04).

Ancestry misses squash merges and copied files.  For every PR this compares,
path by path, the blob at the PR head with the blob on main, over the paths the
PR changes relative to its merge base with its own base branch.  A deleted path
counts as included when main no longer has it.  Read-only; needs a local clone
that has `main` and the PR heads, e.g. a blobless bare clone:

    git clone --bare --filter=blob:none <repo-url> bare.git
    git -C bare.git fetch --filter=blob:none origin '+refs/pull/*/head:refs/pr/*'
    python3 -I -B docs/maintenance/content_inclusion.py bare.git health/DATE.json

The second argument is a health.py JSON report (for the PR list and bases).
Output: one JSON row per PR with changed paths, paths identical to main and
the included fraction.  1.0 marks a close-as-integrated candidate; it is not an
authorization to close.
"""

import json
import subprocess
import sys


def git(repo, *args):
    return subprocess.run(["git", "-C", repo] + list(args), check=True,
                          capture_output=True, text=True).stdout


def tree(repo, ref):
    out = {}
    for line in git(repo, "ls-tree", "-r", ref).splitlines():
        meta, path = line.split("\t", 1)
        out[path] = meta.split()[2]
    return out


def main(argv):
    if len(argv) != 3:
        sys.exit(__doc__)
    repo, report = argv[1], json.load(open(argv[2], encoding="utf-8"))
    main_tree = tree(repo, "main")
    rows = []
    for pr in report["open_prs"]:
        head = "refs/pr/{}".format(pr["number"])
        base = pr["base"]
        try:
            moved = git(repo, "rev-parse", head).strip() != pr["head_sha"]
            mb = git(repo, "merge-base", head, base).strip()
        except subprocess.CalledProcessError:
            rows.append({"number": pr["number"], "error": "missing ref"})
            continue
        head_tree = tree(repo, head)
        same = changed = 0
        for line in git(repo, "diff", "--name-status", "--no-renames", mb, head).splitlines():
            status, path = line.split("\t", 1)
            changed += 1
            if status == "D":
                same += path not in main_tree
            else:
                same += main_tree.get(path) == head_tree.get(path)
        rows.append({"number": pr["number"], "base": base, "head_moved_since_report": moved,
                     "changed_paths": changed, "identical_to_main": same,
                     "included_fraction": round(same / changed, 4) if changed else None})
    print(json.dumps({"schema": "susy-content-inclusion-v1", "health_report": report["observed_at_utc"],
                      "main": git(repo, "rev-parse", "main").strip(), "rows": rows}, indent=1))


if __name__ == "__main__":
    main(sys.argv)
